'use strict';
// 新化炸弹联网版：Node原生http，零依赖。Render免费版直接 node server.js
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto'),zlib=require('zlib'),net=require('net'),tls=require('tls');
const E=require('./engine');
const MJ=require('./mahjong');
const PORT=process.env.PORT||3000;
const rooms=new Map();
const uid=()=>crypto.randomBytes(8).toString('hex');
const roomCode=()=>{let c;do{c=String(crypto.randomInt(100000,1000000));}while(rooms.has(c));return c;};
const randInt=n=>crypto.randomInt(n); // 切牌明牌位置/电脑切点也走crypto，不用Math.random
function cryptoShuffle(a){for(let i=a.length-1;i>0;i--){const j=crypto.randomInt(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;} // 洗牌crypto随机（炸弹牌堆）
function cleanName(name,fallback='玩家'){const t=String(name??'').replace(/[\u0000-\u001f\u007f<>]/g,'').trim();
  return [...t].slice(0,12).join('')||fallback;} // 名字截断12字，防超长/XSS字符
function clientIp(req){const xf=String(req.headers['x-forwarded-for']||'').split(',')[0].trim();
  return xf||req.socket.remoteAddress||'unknown';}
// 接口限流（按IP+类别，1分钟窗口）：开房最严防刷房，state长轮询放宽防误伤同WiFi多人
const rateBuckets=new Map();
const RATE_LIMITS={create:20,join:60,state:900,api:600,auth:30};
function rateOk(ip,bucket){const now=Date.now(),key=ip+'|'+bucket;
  let b=rateBuckets.get(key);
  if(!b||now>=b.reset){b={n:0,reset:now+60000};rateBuckets.set(key,b);}
  return ++b.n<=RATE_LIMITS[bucket];}
const MAX_ROOMS=500;
const BOT_NAMES=['老周','小梅','阿强','发财'];
// 语音/音效事件队列：前端按seq增量播放，电脑连出/不要/包庄不漏报
function pushEvent(room,kind,seat,extra={}){room.events=room.events||[];room.eventSeq=(room.eventSeq||0)+1;
  room.events.push({seq:room.eventSeq,kind,seat,...extra});if(room.events.length>60)room.events.splice(0,room.events.length-60);notifyRoom(room);}
// 流畅:长轮询事件唤醒——状态一变立刻叫醒挂着的请求,不再每200ms轮询检查(平均少等100ms,也省CPU)
function notifyRoom(room){if(!room||!room._waiters)return;const ws=[...room._waiters];room._waiters.clear();ws.forEach(w=>{try{w();}catch(e){}});}
function sanitizeOpts(o={}){
  const pick=(v,arr,d)=>arr.includes(v)?v:d;
  const bool=(v,d)=>typeof v==='boolean'?v:d;
  const game=o.game==='mahjong'?'mahjong':'bomb';
  return {
    game,
    decks:pick(+o.decks,[2,3,4,6],3),
    rounds:pick(+o.rounds,[8,16,24,0],8), // 0=不限
    players:game==='mahjong'?4:pick(+o.players,[2,4],4),
    birds:pick(+o.birds,[2,4,6,8],6), // 红中麻将抓鸟数
    baiban:pick(o.baiban,['extra','double'],'extra'), // 白板胡（无红中自摸）：多抓两鸟（默认）/翻倍
    base:pick(+o.base,[1,2,5,10],1),
    xiMode:pick(o.xiMode,['mul','add'],'mul'),
    showRemain:bool(o.showRemain,true),
    shuffle:bool(o.shuffle,true),
    lastSplit:true, // 拆炸无限制，旧选项忽略
    xi:bool(o.xi,true),
    straight:true,  // 单顺固定可出（旧opts忽略）
    jokers:bool(o.jokers,true),       // 王赖子开关：4副八王/6副十二王，关=无王
    baoMing:false,  // 包庄固定不亮牌（旧opts忽略）
    four5:bool(o.four5,true),
    four2:bool(o.four2,true),
    stats:bool(o.stats,true),
  };
}
function newRoom(hostName,opts){
  const room={code:roomCode(),hostId:null,opts:sanitizeOpts(opts),
    players:[],spectators:[],specLocks:{},phase:'lobby',round:0,scores:{},historySnapshot:{},stats:{},log:[],events:[],eventSeq:0,actionSeq:0,playedPointCounts:{5:0,10:0,13:0},pointTotals:null,createdAt:Date.now(),lastActive:Date.now()};
  rooms.set(room.code,room);return room;
}
function validCharacter(c){return c==='m'?'m':'f';} // 角色：f女/m男，旧客户端不带默认女
const OUTFITS=['beggar','denim','redgold','gown','dress','hoodie','biker'];
function validOutfit(o){return OUTFITS.includes(o)?o:'beggar';}
const TITLES=['炸弹新秀','牌桌老手','喜分高手','炸弹大师','新化炸弹王']; // 称号纯装饰自选，不绑数据
function validTitle(t){return TITLES.includes(t)?t:TITLES[0];}
function botTitle(){return TITLES[Math.floor(Math.random()*TITLES.length)];} // 服装：所有人默认乞丐装，旧客户端不带也默认乞丐装
// 服装权限：不对外开放，普通玩家/电脑强制牛仔T恤；只有带owner解锁标记的设备可换6套（防改本地绕过，服务端说了算）
const OWNER_KEY='xhb2026';
function isOwnerReq(b){return !!(b&&b.owner===OWNER_KEY);}
function gatedOutfit(b,o){return isOwnerReq(b)?validOutfit(o):'beggar';}
// ===== 账号存分：注册/登录（scrypt哈希）+ 历史总分/战绩持久化 =====
// 数据库走环境变量 DATABASE_URL（Postgres连接串，Supabase/Neon免费版均可）；
// 无DATABASE_URL时内存模式照常玩（服务重启账号数据会丢，接上数据库后自动持久化）。
// 零依赖：下面是最小Postgres客户端（TLS+SCRAM-SHA-256+简单查询协议，参数转义防注入），
// 不用装pg包，扁平部署只传server.js即可。
function pgError(payload){let off=0;const f={};
  while(off<payload.length&&payload[off]!==0){const code=String.fromCharCode(payload[off]);
    const end=payload.indexOf(0,off+1);if(end<0)break;f[code]=payload.slice(off+1,end).toString();off=end+1;}
  const e=new Error(f.M||'数据库错误');e.pgCode=f.C;return e;}
function pgMsg(type,payload){const b=Buffer.alloc(5+payload.length);
  b[0]=type.charCodeAt(0);b.writeInt32BE(payload.length+4,1);payload.copy(b,5);return b;}
const pgCstr=s=>Buffer.from(String(s)+'\0');
function parsePgConn(connStr){
  // 容错解析：密码含未编码特殊字符（@ # ? / 等）时new URL会把主机/密码截错导致认证失败；
  // 以最后一个@分隔userinfo与主机，密码原样保留（已编码的%XX正常解码）。
  const s=String(connStr||'').trim().replace(/^["']|["']$/g,'');
  const dec=v=>{try{return decodeURIComponent(v);}catch(e){return v;}};
  const schemeEnd=s.indexOf('://');const rest=schemeEnd>=0?s.slice(schemeEnd+3):s;
  const at=rest.lastIndexOf('@');
  if(at<0){const u=new URL(s);return{user:dec(u.username||''),password:dec(u.password||''),
    host:u.hostname,port:+u.port||5432,database:dec((u.pathname||'').slice(1)),
    sslmode:(u.searchParams.get('sslmode')||'').toLowerCase()};}
  const userinfo=rest.slice(0,at);let hostpart=rest.slice(at+1);
  const colon=userinfo.indexOf(':');
  const user=dec(colon>=0?userinfo.slice(0,colon):userinfo);
  const password=dec(colon>=0?userinfo.slice(colon+1):'');
  let query='';const q=hostpart.indexOf('?');
  if(q>=0){query=hostpart.slice(q+1);hostpart=hostpart.slice(0,q);}
  let database='';const slash=hostpart.indexOf('/');
  if(slash>=0){database=dec(hostpart.slice(slash+1));hostpart=hostpart.slice(0,slash);}
  let host=hostpart,port=5432;
  if(hostpart.startsWith('[')){const e=hostpart.indexOf(']');host=hostpart.slice(1,e);
    if(hostpart[e+1]===':')port=+hostpart.slice(e+2)||5432;}
  else{const c=hostpart.lastIndexOf(':');
    if(c>0&&/^\d+$/.test(hostpart.slice(c+1))){host=hostpart.slice(0,c);port=+hostpart.slice(c+1);}}
  const sslmode=(new URLSearchParams(query).get('sslmode')||'').toLowerCase();
  return{user,password,host,port,database,sslmode};}
class PgClient{
  constructor(connStr){const c=parsePgConn(connStr);
    this.user=c.user;this.password=c.password;
    this.database=c.database||this.user;
    this.host=c.host;this.port=c.port;
    this.sslmode=c.sslmode;
    // 脱敏诊断（不含密码/项目ref原文）：定位连接串格式问题用
    this.diag={hostKind:/pooler\.supabase\.com$/.test(this.host)?'supabase-pooler'
        :/^db\..*\.supabase\.co$/.test(this.host)?'supabase-direct'
        :/supabase/.test(this.host)?'supabase-other':'other',
      port:this.port,userPrefix:this.user.split('.')[0],userHasRef:this.user.includes('.'),
      passLen:this.password.length,passHasSpecial:/[^A-Za-z0-9]/.test(this.password),
      passIsPlaceholder:/YOUR-PASSWORD/i.test(this.password),
      database:this.database,sslmode:this.sslmode||'(none)'};
    const local=['localhost','127.0.0.1','::1'].includes(this.host);
    this.ssl=this.sslmode==='disable'?false:(this.sslmode?true:!local);
    this.sock=null;this.buf=Buffer.alloc(0);this.handler=null;
    this.chain=Promise.resolve();this.connecting=null;}
  query(sql,params=[]){const run=()=>this._query(sql,params);
    const p=this.chain.then(run,run);this.chain=p.catch(()=>{});return p;}
  async _ensure(){if(this.sock&&!this.sock.destroyed)return;
    if(!this.connecting)this.connecting=this._connect().finally(()=>{this.connecting=null;});
    return this.connecting;}
  _drop(){if(this.sock){try{this.sock.destroy();}catch(e){}}this.sock=null;this.handler=null;}
  _send(b){if(!this.sock)throw new Error('数据库未连接');this.sock.write(b);}
  _onData(d){this.buf=Buffer.concat([this.buf,d]);
    while(this.buf.length>=5){const len=this.buf.readInt32BE(1);
      if(len<4||this.buf.length<1+len)break;
      const type=String.fromCharCode(this.buf[0]),payload=this.buf.slice(5,1+len);
      this.buf=this.buf.slice(1+len);
      if(this.handler)this.handler({type,payload});}}
  _connect(){return new Promise((resolve,reject)=>{
    let settled=false;
    const to=setTimeout(()=>fail(new Error('数据库连接超时')),10000);
    const fail=e=>{if(settled)return;settled=true;clearTimeout(to);this._drop();reject(e);};
    const done=()=>{if(settled)return;settled=true;clearTimeout(to);resolve();};
    const attach=sock=>{this.sock=sock;this.buf=Buffer.alloc(0);let scram=null;
      sock.on('data',d=>this._onData(d));
      sock.on('error',e=>{if(this.handler)this.handler({type:'_error',error:e});else if(!settled)fail(e);});
      sock.on('close',()=>{const h=this.handler;this.sock=null;
        if(h)h({type:'_error',error:new Error('数据库连接已断开')});});
      this.handler=m=>{
        if(m.type==='_error')return fail(m.error);
        if(m.type==='E')return fail(pgError(m.payload));
        if(m.type==='R'){const code=m.payload.readInt32BE(0);
          try{
            if(code===0){/* 认证通过，等ReadyForQuery */}
            else if(code===3)this._send(pgMsg('p',pgCstr(this.password)));
            else if(code===5){const salt=m.payload.slice(4,8);
              const inner=crypto.createHash('md5').update(this.password+this.user).digest('hex');
              const outer=crypto.createHash('md5').update(Buffer.concat([Buffer.from(inner),salt])).digest('hex');
              this._send(pgMsg('p',pgCstr('md5'+outer)));}
            else if(code===10){const nonce=crypto.randomBytes(18).toString('base64');
              scram={nonce,bare:'n=,r='+nonce};
              const first=Buffer.from('n,,'+scram.bare),len=Buffer.alloc(4);
              len.writeInt32BE(first.length);
              this._send(pgMsg('p',Buffer.concat([pgCstr('SCRAM-SHA-256'),len,first])));}
            else if(code===11){const s=m.payload.slice(4).toString();
              const parts={};s.split(',').forEach(x=>{parts[x[0]]=x.slice(2);});
              if(!scram||!parts.r||!parts.r.startsWith(scram.nonce))return fail(new Error('数据库认证失败'));
              const salted=crypto.pbkdf2Sync(this.password,Buffer.from(parts.s,'base64'),+parts.i,32,'sha256');
              const clientKey=crypto.createHmac('sha256',salted).update('Client Key').digest();
              const storedKey=crypto.createHash('sha256').update(clientKey).digest();
              const finalNoProof='c=biws,r='+parts.r;
              const authMsg=scram.bare+','+s+','+finalNoProof;
              const sig=crypto.createHmac('sha256',storedKey).update(authMsg).digest();
              const proof=Buffer.from(clientKey.map((v,i)=>v^sig[i])).toString('base64');
              scram.serverKey=crypto.createHmac('sha256',salted).update('Server Key').digest();
              scram.authMsg=authMsg;
              // SASLResponse是裸字节串、不是NUL结尾字符串（与明文密码消息不同）：
              // 多带一个'\0'会让Postgres/Supavisor判inputlen!=strlen(input)，
              // 直接08P01 protocol violation during authentication，proof根本轮不到校验。
              this._send(pgMsg('p',Buffer.from(finalNoProof+',p='+proof)));}
            else if(code===12){const s=m.payload.slice(4).toString();
              const parts={};s.split(',').forEach(x=>{parts[x[0]]=x.slice(2);});
              if(parts.e||!scram)return fail(new Error('数据库认证失败'));
              const expect=crypto.createHmac('sha256',scram.serverKey).update(scram.authMsg).digest('base64');
              if(parts.v!==expect)return fail(new Error('数据库认证校验失败'));}
            else return fail(new Error('数据库认证方式不支持:'+code));
          }catch(e){fail(e);}}
        else if(m.type==='Z'){this.handler=null;done();}};
      const params=Buffer.concat([pgCstr('user'),pgCstr(this.user),pgCstr('database'),pgCstr(this.database),
        pgCstr('client_encoding'),pgCstr('UTF8'),Buffer.from([0])]);
      const head=Buffer.alloc(8);head.writeInt32BE(params.length+8,0);head.writeInt32BE(196608,4);
      sock.write(Buffer.concat([head,params]));};
    const plain=net.connect(this.port,this.host);
    plain.once('error',fail);
    plain.once('connect',()=>{
      if(!this.ssl){plain.removeListener('error',fail);attach(plain);return;}
      const req=Buffer.alloc(8);req.writeInt32BE(8,0);req.writeInt32BE(80877103,4);plain.write(req);
      plain.once('data',d=>{
        if(String.fromCharCode(d[0])!=='S'){
          if(['require','verify-ca','verify-full'].includes(this.sslmode))return fail(new Error('数据库不支持SSL'));
          plain.removeListener('error',fail);attach(plain);return;}
        const secure=tls.connect({socket:plain,servername:this.host,
          // sslmode=require/prefer只要求加密不校验证书链（与libpq/pg一致）；
          // Supabase pooler证书链Node默认根证书验不过会直接断，之前误当verify-full导致账号503。
          rejectUnauthorized:['verify-ca','verify-full'].includes(this.sslmode)});
        secure.once('error',fail);
        secure.once('secureConnect',()=>{secure.removeListener('error',fail);attach(secure);});});});
  });}
  async _query(sql,params){
    await this._ensure();
    return new Promise((resolve,reject)=>{
      const rows=[];let fields=[],err=null,settled=false;
      const to=setTimeout(()=>{finish(new Error('数据库查询超时'));this._drop();},10000);
      const finish=e=>{if(settled)return;settled=true;clearTimeout(to);this.handler=null;
        if(e)reject(e);else resolve(rows);};
      this.handler=m=>{
        if(m.type==='_error')return finish(m.error);
        if(m.type==='T'){let off=2;const n=m.payload.readInt16BE(0);fields=[];
          for(let i=0;i<n;i++){const end=m.payload.indexOf(0,off);
            fields.push(m.payload.slice(off,end).toString());off=end+1+18;}}
        else if(m.type==='D'){let off=2;const n=m.payload.readInt16BE(0);const row={};
          for(let i=0;i<n;i++){const len=m.payload.readInt32BE(off);off+=4;
            row[fields[i]]=len<0?null:m.payload.slice(off,off+len).toString();
            off+=Math.max(0,len);}
          rows.push(row);}
        else if(m.type==='E')err=pgError(m.payload);
        else if(m.type==='Z')finish(err);};
      try{
        // 简单查询协议：Supabase transaction pooler不支持预备语句，扩展协议会被拒；
        // 参数在此转义成字面量（单引号翻倍），防注入。
        const lit=v=>v==null?'NULL':(typeof v==='number'?String(v):"'"+String(v).replace(/'/g,"''")+"'");
        const q=sql.replace(/\$(\d+)/g,(m,n)=>lit(params[+n-1]));
        this._send(pgMsg('Q',pgCstr(q)));
      }catch(e){finish(e);}});
  }
}
const accountDbUrl=process.env.DATABASE_URL||'';
const accountStore={mode:accountDbUrl?'postgres':'memory',
  accounts:new Map(),sessions:new Map(),pg:null,initPromise:null,lastDbError:null,
  noteDbError(e){this.lastDbError={at:new Date().toISOString(),
    code:e.code||'',pgCode:e.pgCode||'',message:String(e.message||e).slice(0,200)};
    console.error('数据库连接失败',JSON.stringify(this.pg?this.pg.diag:{}),
      this.lastDbError.code,this.lastDbError.pgCode,this.lastDbError.message);},
  async init(){if(this.mode==='memory')return;
    if(!this.initPromise){this.pg=this.pg||new PgClient(accountDbUrl);
      this.initPromise=(async()=>{
        await this.pg.query('CREATE TABLE IF NOT EXISTS xhb_accounts(username_key TEXT PRIMARY KEY,username TEXT NOT NULL,pass_hash TEXT NOT NULL,total_score BIGINT NOT NULL DEFAULT 0,games INTEGER NOT NULL DEFAULT 0,wins INTEGER NOT NULL DEFAULT 0,losses INTEGER NOT NULL DEFAULT 0,created_at TIMESTAMPTZ NOT NULL DEFAULT now(),updated_at TIMESTAMPTZ NOT NULL DEFAULT now())');
        await this.pg.query('CREATE TABLE IF NOT EXISTS xhb_sessions(token_hash TEXT PRIMARY KEY,username_key TEXT NOT NULL REFERENCES xhb_accounts(username_key) ON DELETE CASCADE,expires_at TIMESTAMPTZ NOT NULL,created_at TIMESTAMPTZ NOT NULL DEFAULT now())');
        await this.pg.query('DELETE FROM xhb_sessions WHERE expires_at<=now()');
      })().catch(e=>{this.initPromise=null;this.noteDbError(e);throw e;});}
    return this.initPromise;},
  rowToAccount(r){return r?{key:r.username_key,username:r.username,passHash:r.pass_hash,
    totalScore:+r.total_score||0,games:+r.games||0,wins:+r.wins||0,losses:+r.losses||0}:null;},
  async create(a){await this.init();
    if(this.mode==='memory'){if(this.accounts.has(a.key))return null;
      const rec={...a,totalScore:0,games:0,wins:0,losses:0};this.accounts.set(a.key,rec);return {...rec};}
    try{const rows=await this.pg.query(
      'INSERT INTO xhb_accounts(username_key,username,pass_hash) VALUES($1,$2,$3) RETURNING *',
      [a.key,a.username,a.passHash]);return this.rowToAccount(rows[0]);}
    catch(e){if(e.pgCode==='23505')return null;throw e;}},
  async get(key){await this.init();
    if(this.mode==='memory'){const a=this.accounts.get(key);return a?{...a}:null;}
    const rows=await this.pg.query('SELECT * FROM xhb_accounts WHERE username_key=$1',[key]);
    return this.rowToAccount(rows[0]);},
  async createSession(tokenHash,key,expires){await this.init();
    if(this.mode==='memory'){this.sessions.set(tokenHash,{key,expires});return;}
    await this.pg.query('INSERT INTO xhb_sessions(token_hash,username_key,expires_at) VALUES($1,$2,$3)',
      [tokenHash,key,new Date(expires).toISOString()]);},
  async getByToken(tokenHash){await this.init();
    if(this.mode==='memory'){const s=this.sessions.get(tokenHash);
      if(!s||s.expires<=Date.now()){this.sessions.delete(tokenHash);return null;}
      const a=this.accounts.get(s.key);return a?{...a}:null;}
    const rows=await this.pg.query(
      'SELECT a.* FROM xhb_sessions s JOIN xhb_accounts a ON a.username_key=s.username_key WHERE s.token_hash=$1 AND s.expires_at>now()',
      [tokenHash]);return this.rowToAccount(rows[0]);},
  async deleteSession(tokenHash){await this.init();
    if(this.mode==='memory'){this.sessions.delete(tokenHash);return;}
    await this.pg.query('DELETE FROM xhb_sessions WHERE token_hash=$1',[tokenHash]);},
  async applyResult(key,delta,win,lose){await this.init();
    if(this.mode==='memory'){const a=this.accounts.get(key);if(!a)return null;
      a.totalScore+=delta;a.games++;a.wins+=win;a.losses+=lose;return {...a};}
    const rows=await this.pg.query(
      'UPDATE xhb_accounts SET total_score=total_score+$2,games=games+1,wins=wins+$3,losses=losses+$4,updated_at=now() WHERE username_key=$1 RETURNING *',
      [key,delta,win,lose]);return this.rowToAccount(rows[0]);}
};
function cleanUsername(u){const t=String(u??'').trim();
  if([...t].length<2||[...t].length>20||/[\s\u0000-\u001f\u007f<>'"\\]/.test(t))return null;return t;}
const usernameKey=u=>u.toLowerCase();
function validPassword(p){return typeof p==='string'&&p.length>=6&&p.length<=72;}
const scryptAsync=(pw,salt)=>new Promise((res,rej)=>
  crypto.scrypt(pw,salt,64,{N:16384,r:8,p:1,maxmem:64*1024*1024},(e,k)=>e?rej(e):res(k)));
async function hashPassword(pw){const salt=crypto.randomBytes(16);
  const key=await scryptAsync(pw,salt);
  return 'scrypt$16384$8$1$'+salt.toString('base64')+'$'+key.toString('base64');}
async function verifyPassword(pw,stored){try{
  const parts=String(stored||'').split('$');
  if(parts.length!==6||parts[0]!=='scrypt')return false;
  const salt=Buffer.from(parts[4],'base64'),expect=Buffer.from(parts[5],'base64');
  const key=await scryptAsync(pw,salt);
  return key.length===expect.length&&crypto.timingSafeEqual(key,expect);
}catch(e){return false;}}
const tokenHashOf=t=>crypto.createHash('sha256').update(String(t)).digest('hex');
function publicAccount(a){return a?{username:a.username,totalScore:a.totalScore,
  games:a.games,wins:a.wins,losses:a.losses,storage:accountStore.mode}:null;}
async function issueSession(account){const token=crypto.randomBytes(32).toString('base64url');
  await accountStore.createSession(tokenHashOf(token),account.key,Date.now()+30*24*3600e3);
  return token;}
async function accountFromToken(token){
  if(!token||typeof token!=='string'||token.length>200)return null;
  return accountStore.getByToken(tokenHashOf(token));}
async function resolveAccountForRoom(b){
  if(!b||!b.accountToken)return null;
  const a=await accountFromToken(b.accountToken);
  if(!a){const e=new Error('登录已过期，请重新登录');e.status=401;throw e;}
  return a;}
function bindAccountToPlayer(room,p,account){
  p.accountKey=account?account.key:null;
  if(account){room.scores[p.id]=account.totalScore;
    room.historySnapshot[p.id]=account.totalScore;
    room.stats[p.id]={win:account.wins,lose:account.losses};}}
// 结算存分队列：settle是同步的，存分异步排队写库（失败重试3次），不卡牌局
let accountWriteChain=Promise.resolve();
function queueAccountResults(entries){if(!entries.length)return accountWriteChain;
  const run=async()=>{for(const e of entries){let lastErr=null;
    for(let attempt=0;attempt<3;attempt++){
      try{await accountStore.applyResult(e.key,e.delta,e.win?1:0,e.lose?1:0);lastErr=null;break;}
      catch(err){lastErr=err;if(attempt<2)await new Promise(r=>setTimeout(r,300*(attempt+1)));}}
    if(lastErr)console.error('账号存分失败',e.key,lastErr.message);}};
  accountWriteChain=accountWriteChain.then(run,run);return accountWriteChain;}
function flushAccountWrites(){return accountWriteChain;}
function queueRoomAccountResults(room,deltas,winSeats,loseSeats){
  const entries=[];
  room.players.forEach(p=>{if(p.accountKey)entries.push({key:p.accountKey,
    delta:deltas[p.seat]||0,win:winSeats.includes(p.seat),lose:loseSeats.includes(p.seat)});});
  return queueAccountResults(entries);}
function maybeQueueMahjongAccountResults(room){
  if(!room||room.phase!=='settled'||!room.settlement||room.settlement.game!=='mahjong')return;
  if(room._accountAppliedRound===room.round)return;
  room._accountAppliedRound=room.round;
  const w=room.settlement.winner;
  queueRoomAccountResults(room,room.settlement.deltas||[],
    w>=0?[w]:[],w>=0?[0,1,2,3].filter(s=>s!==w):[]);}
// 账号接口：注册/登录/查我/退出。游客不带token照常玩，服装owner解锁与账号无关、保留原样
async function handleAccountApi(res,url,b){
  try{
    if(url.pathname==='/api/account/health'){
      // 脱敏诊断：只报连接串形状与最近错误，不暴露密码/项目ref
      let db='memory';
      if(accountStore.mode==='postgres'){
        try{await accountStore.init();db='ok';accountStore.lastDbError=null;}
        catch(e){db='error';}}
      return send(res,{ok:db!=='error',mode:accountStore.mode,db,
        diag:accountStore.pg?accountStore.pg.diag:null,
        lastError:accountStore.lastDbError});}
    if(url.pathname==='/api/account/register'){
      const username=cleanUsername(b.username);
      if(!username)return send(res,{error:'账号要2-20个字，不能有空格'},400);
      if(!validPassword(b.password))return send(res,{error:'密码至少6位'},400);
      const passHash=await hashPassword(b.password);
      const account=await accountStore.create({key:usernameKey(username),username,passHash});
      if(!account)return send(res,{error:'这个账号已注册，换一个或直接登录'},409);
      const token=await issueSession(account);
      return send(res,{ok:true,token,account:publicAccount(account)});}
    if(url.pathname==='/api/account/login'){
      const username=cleanUsername(b.username);
      if(!username||!validPassword(b.password))return send(res,{error:'账号或密码不对'},401);
      const account=await accountStore.get(usernameKey(username));
      const ok=account?await verifyPassword(b.password,account.passHash)
        :(await hashPassword(b.password),false); // 不存在的账号也算一次哈希，防时序枚举
      if(!ok)return send(res,{error:'账号或密码不对'},401);
      const token=await issueSession(account);
      return send(res,{ok:true,token,account:publicAccount(account)});}
    if(url.pathname==='/api/account/me'){
      const account=await accountFromToken(b.token||b.accountToken);
      if(!account)return send(res,{error:'登录已过期，请重新登录'},401);
      return send(res,{ok:true,account:publicAccount(account)});}
    if(url.pathname==='/api/account/logout'){
      const t=b.token||b.accountToken;
      if(t&&typeof t==='string')await accountStore.deleteSession(tokenHashOf(t));
      return send(res,{ok:true});}
    return send(res,{error:'未知接口'},404);
  }catch(e){accountStore.noteDbError(e);
    console.error('账号接口失败',url.pathname,e.pgCode||'',e.code||'',e.message);
    return send(res,{error:'账号服务暂不可用，稍后再试'},503);}
}

function validAvatar(a){return (typeof a==='string'&&a.length<=70000&&/^data:image\/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$/.test(a))?a:null;}
function addPlayer(room,name,isBot=false,avatar=null,character=null,outfit=null,owner=false,account=null,title=null){
  const p={id:uid(),name:isBot?(name||'电脑'):cleanName(name),isBot,avatar:isBot?null:validAvatar(avatar),character:isBot?(room.players.length%2?'m':'f'):validCharacter(character),outfit:(!isBot&&owner)?validOutfit(outfit):'beggar',ownerUnlocked:!!(!isBot&&owner),title:isBot?botTitle():validTitle(title),accountKey:(!isBot&&account)?account.key:null,seat:room.players.length,hand:[],captured:0,finished:0,dealtJokers:0,jokerXi:0,auto:isBot,autoEpoch:0,autoSeq:0,ready:!!isBot,connected:true,lastSeen:Date.now()};
  room.players.push(p);room.scores[p.id]=room.scores[p.id]||0;room.historySnapshot[p.id]=room.historySnapshot[p.id]||0;room.stats[p.id]=room.stats[p.id]||{win:0,lose:0};
  if(!isBot&&account)bindAccountToPlayer(room,p,account); // 登录玩家历史总分/战绩带进房间
  return p;
}
// 观战：不占座位、不影响开局/补电脑/结算；每局只能选一家看手牌，选定锁定，下一局重选
function specList(room){return room.spectators=room.spectators||[];}
function addSpectator(room,name,avatar,ip){
  const sp={id:uid(),name:cleanName(name,'观战'),avatar:validAvatar(avatar),ip:ip||null,watchSeat:null,watchId:null,watchRound:-1,connected:true,lastSeen:Date.now()};
  // 观战退出后同IP同局不能换家重进：退出时锁的所选座位直接恢复，本局锁定
  const lock=ip&&room.specLocks?room.specLocks[ip]:null;
  if(lock&&lock.left&&lock.round===room.round&&room.phase!=='lobby'&&room.phase!=='settled'){ // 只锁退出后重进，同WiFi其他观众不受影响
    sp.watchSeat=lock.watchSeat;sp.watchId=lock.watchId;sp.watchRound=lock.round;}
  specList(room).push(sp);return sp;}
function resolveWatchSeat(room,spec){if(!spec||spec.watchSeat==null)return null;
  const byId=spec.watchId?room.players.find(p=>p.id===spec.watchId):null; // 分组调座后跟着人走
  if(byId)return byId.seat;
  return spec.watchSeat<room.players.length?spec.watchSeat:null;} // 电脑被真人顶替时看同座位
function specView(room,spec){if(!spec)return null;
  const seat=resolveWatchSeat(room,spec);
  const watching=seat!=null&&spec.watchRound===room.round&&room.phase!=='lobby';
  return {name:spec.name,watchSeat:watching?seat:null,watchRound:spec.watchRound,locked:watching,
    needPick:!watching&&room.phase!=='lobby'&&room.phase!=='settled'};}
function nextBotName(room){const used=new Set(room.players.map(p=>p.name));
  return BOT_NAMES.find(n=>!used.has(n))||('电脑'+(room.players.filter(p=>p.isBot).length+1));}
function fillBots(room){while(room.players.length<room.opts.players)addPlayer(room,nextBotName(room),true);
  room.players.forEach((p,idx)=>p.seat=idx);}
// 准备界面：炸弹房全真人准备才开局（空座电脑补位、电脑默认已准备）；
// 服务端判定开局，phase=lobby才可触发，防重复开局/竞态。麻将沿用房主开局，不走这里。
function tryStartReady(room){
  if(!room||room.phase!=='lobby'||room.opts.game==='mahjong')return false;
  const humans=room.players.filter(p=>!p.isBot);
  if(!humans.length||!humans.every(p=>p.ready))return false;
  startRound(room);return true;}
function startRound(room){
  fillBots(room);room.players.forEach(p=>{if(!p.isBot){p.auto=false;p.autoEpoch=(p.autoEpoch||0)+1;}p.ready=!!p.isBot;}); // 每局真人托管自动取消+托管版本+1：弱网迟到的旧开托管请求版本过期直接拒绝，防跨局自动不要；准备状态开局即清
  room.round++;room.specLocks={}; // 新一局观战可重新选家，旧锁清掉
  if(room.opts.game==='mahjong'){
    room.historySnapshot={};room.players.forEach(p=>room.historySnapshot[p.id]=room.scores[p.id]||0);
    room.players.forEach(p=>{p.hand=[];p.captured=0;p.finished=0;});
    room.teams=null;room.trick=null;room.ming=null;room.banker=null;room.xiEvents=[];room.finishOrder=[];
    MJ.start(room);return;
  }
  // 局内历史总分快照=上一局结算后的值：本局抓分/喜分只是局内分，
  // 结算前绝不加进历史总分/单局分；只有settle()把单局结算分加进scores，
  // 结算界面才显示新历史总分。下一局快照刷新为结算后的值。
  room.historySnapshot={};room.players.forEach(p=>room.historySnapshot[p.id]=room.scores[p.id]||0);
  let deck=E.buildDeck(room.opts.decks,room.opts.jokers);
  if(room.opts.shuffle)deck=cryptoShuffle(deck); // 洗牌关=按牌序发牌；洗牌走crypto随机
  const perHand=deck.length/4; // 每人张数与4人局一致，2人局只发一半牌
  deck=deck.slice(0,perHand*room.opts.players);
  room.players.forEach(p=>{p.hand=[];p.captured=0;p.finished=0;p.dealtJokers=0;p.jokerXi=0;});
  room.deck=deck; // 先切牌翻明牌，切完才发牌，切牌阶段手里没牌
  // 出分窗口统计：按本局实际发出的牌算5/10/K总数（2人局只发一半也准），已出数随出牌累加
  room.pointTotals={5:0,10:0,13:0};deck.forEach(c=>{if(c.rank in room.pointTotals)room.pointTotals[c.rank]++;});
  room.playedPointCounts={5:0,10:0,13:0};
  room.phase='cut';room.cutter=room.round===1?0:(room.lastUpstreamSeat??0);
  // 明牌本来就翻开露在牌堆里（参考图）：开局随机一张翻开，所有人看得见，
  // 玩家滑动选切点、确定切牌；切完按切点轮转牌堆再发，明牌落到谁手里谁优先包庄
  room.cutMingIndex=deck.length?randInt(deck.length):0;
  const mc=deck[room.cutMingIndex]||{rank:5,suit:'♠'};
  room.ming={rank:mc.rank,suit:mc.suit,pos:deck.length?room.cutMingIndex/deck.length:0,joker:mc.joker||null};
  room.cutPos=null;room.banker=null;room.teams=null;room.trick=null;room.turn=null;
  room.xiEvents=[];room.finishOrder=[];room.settlement=null;room.lastPlay=null;room.tailGrab=null;
  room.events=[]; // seq不重置，前端增量不重播
  room.log=[`第${room.round}局开始，${room.players[room.cutter].name}切牌`];
}
function doCut(room,pos){
  // 明牌开局已翻开露在牌堆里（room.cutMingIndex），切牌不翻新牌：
  // pos为玩家滑动选的切点0..1（电脑随机），切完按切点轮转牌堆再发牌，
  // 明牌那张落到谁手里谁优先包庄（同点同花多张时拿到者都算）。
  const deck=room.deck||[];
  let p=(typeof pos==='number'&&isFinite(pos))?pos:randInt(1000000)/1000000;
  p=Math.max(0,Math.min(1,p));
  const idx=deck.length?Math.min(deck.length-1,Math.floor(p*deck.length)):0;
  const mingIdx=(typeof room.cutMingIndex==='number'&&deck[room.cutMingIndex])?room.cutMingIndex:idx;
  const cutCard=deck[mingIdx]||{rank:5,suit:'♠'};
  const r=cutCard.rank,s=cutCard.suit;
  room.cutPos=p;pushEvent(room,'cut',room.cutter);
  room.ming={rank:r,suit:s,pos:deck.length?mingIdx/deck.length:0,joker:cutCard.joker||null};
  // 按切点轮转后发牌
  const rotated=deck.slice(idx).concat(deck.slice(0,idx));
  rotated.forEach((c,i)=>room.players[i%room.opts.players].hand.push(c));
  room.players.forEach(p=>E.sortHand(p.hand));room.deck=null;
  // 王喜抓到就算：发牌后按每人抓到的王张数直接算（4起1喜多一张+1），
  // 之后分开打/配赖子/剩余都保留这份，不重复不双算（recordXi/结算剩余不再算王）。
  // 王数明摆：view下发每人当前王数+王喜，所有人可见（不受余牌开关影响）。
  for(const p of room.players){
    p.dealtJokers=p.hand.filter(c=>c.rank===16).length;
    p.jokerXi=room.opts.xi?E.dealtJokerXi(room.opts.decks,p.dealtJokers,room.opts):0;
    if(p.jokerXi>0){
      room.xiEvents.push({seat:p.seat,rank:16,count:p.dealtJokers,total:p.dealtJokers,jokers:p.dealtJokers,pts:p.jokerXi,played:false,kind:'jokerDealt'});
      room.log.push(p.dealtJokers===0?`${p.name}一张王都没有，无王喜1喜`:`${p.name}抓到${p.dealtJokers}张王，王喜${p.jokerXi}喜`);
    }
  }
  room.mingHolders=room.players.filter(p=>p.hand.some(c=>c.rank===r&&c.suit===s&&(r!==16||c.joker===cutCard.joker))).map(p=>p.seat);
  if(room.opts.players===2){ // 2人1v1：不包庄不分组，拿到明牌者先出
    room.teams=[[0],[1]];room.leaderSeat=room.mingHolders[0]??room.cutter;
    beginPlay(room);room.log.push(`明牌 ${mingName(room.ming)}，2人局${room.players[room.leaderSeat].name}先出`);return;}
  if(room.opts.decks>=4){groupByMing(room);beginPlay(room);room.log.push(`明牌 ${mingName(room.ming)}，${room.opts.decks}副牌不包庄，按明牌分组`);return;}
  room.phase='bao';
  room.baoQueue=[];const start=room.mingHolders[0]??room.cutter;
  for(let i=0;i<4;i++)room.baoQueue.push((start+i)%4); // 逆时针依次问
  room.baoIdx=0;room.turn=room.baoQueue[0];
  room.log.push(`明牌 ${mingName(room.ming)}，${room.players[room.turn].name}先选包庄`);
}
function rankLabel(r){return r===16?'王':r===15?'2':r===14?'A':r===13?'K':r===12?'Q':r===11?'J':String(r);}
function mingName(m){return m&&m.rank===16?(m.joker==='small'?'小王':'大王'):m.suit+rankLabel(m.rank);}
function decideBao(room,seat,want){
  if(room.phase!=='bao'||room.turn!==seat)return;
  if(want){pushEvent(room,'bao',seat);room.banker=seat;beginPlay(room);room.log.push(`${room.players[seat].name}包庄，1打3`);return;}
  pushEvent(room,'nobao',seat);room.log.push(`${room.players[seat].name}不包`);
  room.baoIdx++;
  if(room.baoIdx>=4){groupByMing(room);beginPlay(room);}
  else room.turn=room.baoQueue[room.baoIdx];
}
function groupByMing(room){
  const holder=room.mingHolders[0]??room.cutter;
  let ally=room.mingHolders.find(s=>s!==holder);
  if(ally===undefined)ally=(holder+2)%4; // 两张明牌都在一人手里/无人拿到，对面为盟友
  // 自动调座：盟友换到对面
  const opposite=(holder+2)%4;
  if(ally!==opposite){
    const a=room.players[ally],b=room.players[opposite];
    room.players[ally]=b;room.players[opposite]=a;
    room.players.forEach((p,i)=>p.seat=i);
    // 调座后已记的王喜事件座位同步换（王喜抓到就算，跟着人走）
    for(const e of room.xiEvents||[]){
      if(e.seat===ally)e.seat=opposite;else if(e.seat===opposite)e.seat=ally;
    }
    ally=opposite;
  }
  room.teams=[[holder,ally],[0,1,2,3].filter(s=>s!==holder&&s!==ally)];
  room.leaderSeat=holder;
  room.log.push(`没人包庄，${room.players[holder].name}与${room.players[ally].name}一组`);
}
function beginPlay(room){
  room.phase='play';
  if(room.banker!==null&&room.banker!==undefined){room.teams=[[room.banker],[0,1,2,3].filter(s=>s!==room.banker)];room.leaderSeat=room.banker;}
  room.tailGrab=null;room.turn=room.leaderSeat;room.trick={leader:room.leaderSeat,plays:[],winner:room.leaderSeat,top:null,points:0,passes:0,passSeats:[],lastAction:null};
}
function teamOf(room,seat){return room.teams.findIndex(t=>t.includes(seat));}
function nextActive(room,seat){let s=seat;const n=room.players.length;for(let i=0;i<n;i++){s=(s+1)%n;if(!room.players[s].finished)return s;}return seat;}
function recordXi(room,seat,cards,played,type){
  if(!room.opts.xi)return; // 喜分关
  if(type&&type.type!=='bomb')return; // 从大炸拆出的5K按三带一对出不是炸弹，不算喜；整组5K判炸弹算喜
  // 匹赖子的不算喜：bombXi只按真实同点张数算，赖子补的张数不计入
  const x=E.bombXi(room.opts.decks,cards,room.opts.xiMode,room.opts);if(!x)return;
  if(x.pts>0){room.xiEvents.push({seat,rank:x.rank,count:x.count,total:x.total,jokers:x.jokers,pts:x.pts,played});
    if(played)room.log.push(`${room.players[seat].name} ${x.count}个${rankLabel(x.rank)}，喜${x.pts}喜`);}
}
function playCards(room,seat,cardIds,splitType){
  if(room.phase!=='play'||room.turn!==seat)return {error:'还没轮到你'};
  const p=room.players[seat];
  const cards=p.hand.filter(c=>cardIds.includes(c.id));
  if(cards.length!==cardIds.length)return {error:'牌不存在'};
  const isTail=!!(room.tailGrab&&room.tailGrab.seat===seat); // 接一手抓尾分：必须管上对方最后一手才算抓到
  const target=room.trick.top&&room.trick.winner!==seat?room.trick.top:null;
  // 拆炸按钮：玩家明确选三带才传splitType='triple'，其余值忽略（默认整组炸弹，防伪造判型）
  const t=E.choosePlayType(p.hand,cards,target,{...room.opts,splitType:splitType==='triple'?'triple':undefined});
  if(!t)return {error:'这手牌不成型'};
  // 拆炸无限制：所有炸弹可随心拆成任何牌型，不限最后一手
  if(target&&!E.beats(t,target))return {error:'管不上上家'};
  p.hand=p.hand.filter(c=>!cardIds.includes(c.id));
  recordXi(room,seat,cards,true,t);
  room.trick.plays.push({seat,cards,type:t});room.trick.lastAction={seat,kind:'play',type:t};
  pushEvent(room,'play',seat,{type:t,cards:cards.map(c=>({rank:c.rank,joker:c.joker||null}))});
  room.trick.passSeats=[]; // 出了新牌，之前对旧牌的“不要”标记全清，免得看着像自动不要
  room.actionSeq=(room.actionSeq||0)+1; // 回合号：迟到/重复的出牌不要请求按号拒绝
  room.trick.top=t;room.trick.winner=seat;room.trick.passes=0;
  room.trick.points+=cards.reduce((s,c)=>s+E.pointValue(c.rank),0);
  room.playedPointCounts=room.playedPointCounts||{5:0,10:0,13:0};
  cards.forEach(c=>{if(c.rank in room.playedPointCounts)room.playedPointCounts[c.rank]++;});
  room.lastPlay={seat,cards,type:t};
  room.log.push(`${p.name}出${describe(t)}`);
  if(p.hand.length===0){p.finished=room.finishOrder.length+1;room.finishOrder.push(seat);
    room.log.push(`${p.name}出完，第${p.finished}名`);}
  if(isTail){ // 接上：这手分+桌面分全归他（settle把桌面分加给trick.winner），手里没打出的分不算，只接这一手接完结算
    const tailPoints=room.trick.points,ownPoints=cards.reduce((a,c)=>a+E.pointValue(c.rank),0);
    room.tailGrab=null;room.log.push(`${p.name}接一手管上抓尾分，抓${tailPoints}分`);
    settle(room,{tailGrab:{seat,points:tailPoints,ownPoints}});return {ok:true};}
  advance(room,seat);return {ok:true};
}
function describe(t){const n={single:'单张',pair:'对子',triple:'三张',straight:'顺子',pairchain:'连对',plane:'飞机',bomb:'炸弹'}[t.type];
  return `${n}${rankLabel(t.rank)}(${t.count}张)`;}
function pass(room,seat){
  if(room.phase!=='play'||room.turn!==seat)return {error:'还没轮到你'};
  if(room.tailGrab&&room.tailGrab.seat===seat){ // 接不起/不要：没接起桌面分归打出最后一手那队（trick.winner），然后结算
    const deskWinner=room.trick.winner,deskPoints=room.trick.points;
    room.trick.passes++;room.trick.lastAction={seat,kind:'pass'};pushEvent(room,'pass',seat);room.actionSeq=(room.actionSeq||0)+1;
    room.trick.passSeats=room.trick.passSeats||[];if(!room.trick.passSeats.includes(seat))room.trick.passSeats.push(seat);
    room.log.push(`${room.players[seat].name}接不起不要，桌面分${deskPoints}归${room.players[deskWinner].name}`);
    room.tailGrab=null;settle(room,{tailPass:{seat,deskWinner,deskPoints}});return {ok:true};}
  if(room.trick.winner===seat)return {error:'你领出，不能不要'};
  room.trick.passes++;room.trick.lastAction={seat,kind:'pass'};pushEvent(room,'pass',seat);room.actionSeq=(room.actionSeq||0)+1;room.trick.passSeats=room.trick.passSeats||[];if(!room.trick.passSeats.includes(seat))room.trick.passSeats.push(seat);room.log.push(`${room.players[seat].name}不要`);
  advance(room,seat);return {ok:true};
}
function advance(room,seat){
  const remain=room.players.filter(p=>!p.finished);
  // 尾分：一队都出完（该队最后一人打出最后一手）后，另一队按顺序还能接一手——
  // 必须管上那最后一手，管上桌面分+这手分归接的人；接不起/不要桌面分归打出最后一手那队。
  // 只接一手，接完就结算（没出完的名次按剩余牌数，settle统一排）。
  // 涵盖：1/2名同队剩对方2人、3人出完剩1人、2人局一人出完；
  // 包庄同理：庄家单独一队出完闲家接一手，闲家三人都出完庄家接一手。
  if(!room.tailGrab&&room.teams){
    const doneTeam=room.teams.findIndex(t=>t.every(s=>room.players[s].finished));
    if(doneTeam>=0){
      // 按顺序：从刚出完那人之后找另一队第一个没出完的，只给他接这一手
      let tailSeat=null;const n=room.players.length;
      for(let i=1;i<=n;i++){const s=(seat+i)%n;
        if(!room.players[s].finished&&teamOf(room,s)!==doneTeam){tailSeat=s;break;}}
      if(tailSeat!=null){
        room.tailGrab={seat:tailSeat};room.turn=tailSeat;
        room.log.push(`${room.players[tailSeat].name}接一手抓尾分，管上才抓得到`);
        pushEvent(room,'tail',tailSeat);return;}}}
  // 结束判定：全出完没人可接直接结算；一队出完对方接一手走上面尾分，不再同队自动结算
  if(remain.length===0){settle(room);return;}
  // 一轮结束：其他人都不要，赢家捡分并领出（接风：赢家已出完则下家领出）
  const activeCount=remain.length;
  if(room.trick.passes>=activeCount-1||room.players[room.trick.winner].finished&&room.trick.passes>=activeCount){
    const w=room.players[room.trick.winner];w.captured+=room.trick.points;
    if(room.trick.points)room.log.push(`${w.name}捡${room.trick.points}分`);
    const leader=w.finished?nextActive(room,w.seat):w.seat;
    room.trick={leader,plays:[],winner:leader,top:null,points:0,passes:0,passSeats:[],lastAction:null}; // 本轮结束清掉各家出牌，新一轮领出重新显示
    room.turn=leader;return;
  }
  room.turn=nextActive(room,seat);
}
// 提前结束（手动，不自动）：赢队抓分已包赢且对方已过半干线时才可点。
// 包赢线按抓分±拉分比大小、对方拿光剩余分也追不上算（总分=副数x100）：
// 没上游（上游未定或在对方队，最坏对方上中游拉分打我们）：总分/2+拉分+1
//   2副141、3副211、4副281（如3副211-60=151 > 对方最多89+60=149）
// 有上游（上游已在赢队，拉分最坏为0）：总分/2+1，2副101、3副151、4副201
// 对方已过半干线：对方抓分>半干上限（2副40、3副60、4副80），
// 抓分只增不减，结算时不会半干/全干。桌面分未捡不算进抓分，保守判定。
function earlyEndInfo(room){
  if(!room||room.phase!=='play'||room.tailGrab||!room.teams||room.teams.length!==2||room.opts.players!==4)return null;
  const decks=room.opts.decks,totalPoints=decks*100;
  const pull=40+(decks-2)*20,halfDryMax=40+(decks-2)*20;
  const teamCaptured=room.teams.map(t=>t.reduce((s,seat)=>s+room.players[seat].captured,0));
  const upstreamSeat=room.finishOrder&&room.finishOrder.length?room.finishOrder[0]:null;
  for(let t=0;t<2;t++){
    const hasUpstream=upstreamSeat!=null&&teamOf(room,upstreamSeat)===t;
    const line=hasUpstream?totalPoints/2+1:totalPoints/2+pull+1;
    const opp=1-t;
    if(teamCaptured[t]>=line&&teamCaptured[opp]>halfDryMax)
      return {winTeam:t,captured:teamCaptured[t],opponentCaptured:teamCaptured[opp],
        line,hasUpstream,halfDryMax,pull,totalPoints};
  }
  return null;
}
function earlyEnd(room,seat){
  const info=earlyEndInfo(room);
  if(!info)return {error:'还没达到提前结束条件'};
  if(teamOf(room,seat)!==info.winTeam)return {error:'只有包赢的队伍能提前结束'};
  room.log.push(`${room.players[seat].name}提前结束本局（已包赢）`);
  settle(room,{earlyEnd:info,bySeat:seat}); // 剩余喜照算、名次按剩余牌数，settle统一处理
  return {ok:true,info};
}
function settle(room,opts={}){
  if(room.phase==='settled')return; // 防重复结算：桌面分/剩余喜/历史分只算一次
  // 桌面分归最后大的人，加完立刻清掉桌面分和出牌，
  // 否则结算界面还显示桌面分，看着像抓分+桌面分重复算（3副抓分280+桌面35=315>总分300）
  const deskPoints=room.trick?room.trick.points||0:0;
  const deskWinner=room.trick?room.trick.winner:null;
  if(deskPoints&&deskWinner!=null)room.players[deskWinner].captured+=deskPoints;
  if(room.trick)room.trick={leader:deskWinner,plays:[],winner:deskWinner,top:null,points:0,passes:0,passSeats:[],lastAction:null};
  const remain=room.players.filter(p=>!p.finished).sort((a,b)=>a.hand.length-b.hand.length);
  remain.forEach(p=>{p.finished=room.finishOrder.length+1;room.finishOrder.push(p.seat);});
  // 剩余手牌喜炸展示算喜：按真实同点分组算，王不配给其他点数凑喜；
  // 王组剩余不再算——王喜发牌抓到时已算过，分开打/剩余都不重复。
  for(const p of room.players){const g=E.groupByRank(p.hand);
    for(const [r,cs] of g)if(r!==16&&cs.length>=4)recordXi(room,p.seat,cs,false);}
  const upstream=room.finishOrder[0];room.lastUpstreamSeat=upstream;
  const downstream=room.finishOrder[room.finishOrder.length-1];
  const teamCaptured=room.teams.map(t=>t.reduce((s,seat)=>s+room.players[seat].captured,0));
  // 拉分按队伍算：2副40、3副60、4副80（每加一副+20）；上游与下游同队不拉分
  const pullBase=40+(room.opts.decks-2)*20;
  const sameTeamUD=room.players.length===4&&teamOf(room,upstream)===teamOf(room,downstream);
  const pull=sameTeamUD?0:pullBase;
  // 比大小按抓分±拉分：上游队+pull、对方-pull，差距拉开2倍拉分
  // （不是只给上游队加、对方不扣；如3副我队181、对方上中游119：
  //  我队181-60=121、对方119+60=179，对方赢；我队抓211才包赢）
  const upstreamTeam=teamOf(room,upstream);
  const teamScore=teamCaptured.map((c,t)=>c+(t===upstreamTeam?pull:-pull));
  const winTeam=teamScore[0]===teamScore[1]?teamOf(room,upstream):(teamScore[0]>teamScore[1]?0:1);
  const loseTeam=1-winTeam;
  const deltas=room.players.map(()=>0);const notes=[];
  if(opts.earlyEnd){const e=opts.earlyEnd;
    notes.push(`提前结束：赢队抓分${e.captured}已达包赢线${e.line}（${e.hasUpstream?'有上游':'没上游'}），对方抓分${e.opponentCaptured}已过半干线${e.halfDryMax}，不会半干全干；剩余喜照算，名次按剩余牌数`);}
  const isBao=room.banker!==null&&room.banker!==undefined;
  const loserCaptured=teamCaptured[loseTeam];
  let per=(isBao?2:1)*room.opts.base; // 底分可调，包庄底分=底分x2
  let dry='';
  const upstreamOnLoser=teamOf(room,upstream)===loseTeam;
  const add=(room.opts.decks-2)*20; // 半干上限每加一副+20，下限5不变
  if(loserCaptured===0&&!upstreamOnLoser){per*=4;dry='全干';}
  else if(loserCaptured>=5&&loserCaptured<=40+add&&!upstreamOnLoser){per*=2;dry='半干';}
  if(isBao){
    const bankerWin=winTeam===teamOf(room,room.banker);
    if(bankerWin){room.teams[loseTeam].forEach(s=>deltas[s]-=per);deltas[room.banker]+=per*3;}
    else{deltas[room.banker]-=per*3;room.teams[winTeam].forEach(s=>deltas[s]+=per);}
    notes.push(`包庄底分${room.opts.base*2}${dry?'，'+dry:''}`);
  }else{
    room.teams[loseTeam].forEach(s=>deltas[s]-=per);
    room.teams[winTeam].forEach(s=>deltas[s]+=per);
    notes.push(`底分${room.opts.base}${dry?'，'+dry:''}`);
  }
  const baseDeltas=deltas.slice(); // 单局分拆解：底分部分（含半干/全干/包庄翻倍）
  // 拉分只算进局内分比大小（上游队抓分+pull、对方抓分-pull定胜负），
  // 结算分不加减拉分；包庄拉分同样只比大小、不进结算（庄家不收/赔拉分）。
  // 结算分=底分（含半干/全干/包庄翻倍）+喜分。
  if(pull>0)notes.push(`${isBao?'包庄拉分':'拉分'}${pull}只算局内分比大小（上游队+${pull}、对方-${pull}），结算不加减拉分`);
  else notes.push('上游下游同队，不拉分');
  // 抓分对账写进结算备注：桌面分已归赢家（界面桌面分清零），
  // 没打完的剩余手牌分不算抓分，所以两队抓分合计可能小于总分（每副100分）
  if(opts.tailGrab)notes.push(`接一手抓尾分：${room.players[opts.tailGrab.seat].name}管上抓${opts.tailGrab.points}分（桌面分+这手${opts.tailGrab.ownPoints}分，已计入抓分）`);
  else if(opts.tailPass)notes.push(`接一手没接起：${room.players[opts.tailPass.seat].name}不要，桌面分${opts.tailPass.deskPoints}归${room.players[opts.tailPass.deskWinner].name}（已计入抓分）`);
  else if(deskPoints&&deskWinner!=null)notes.push(`桌面分${deskPoints}归${room.players[deskWinner].name}（已计入抓分）`);
  const remainPoints=room.players.reduce((s,p)=>s+p.hand.reduce((a,c)=>a+E.pointValue(c.rank),0),0);
  if(remainPoints)notes.push(`剩余手牌${remainPoints}分未捡，不算抓分`);
  notes.push('单局结算分已加进历史总分；本局抓分不另加，喜分已含在单局结算分里');
  // 喜分：其他每人扣喜数，出喜者进喜数x(N-1)，零和。
  // 例2喜：出喜者+6、其他每人-2（不是+12/-4，那是4喜）。
  for(const ev of room.xiEvents){
    for(let s=0;s<room.players.length;s++){if(s===ev.seat)deltas[s]+=ev.pts*(room.players.length-1);else deltas[s]-=ev.pts;}
  }
  const xiDeltas=deltas.map((d,i)=>d-baseDeltas[i]); // 单局分拆解：喜分部分
  const breakdown=room.players.map((p,i)=>({base:baseDeltas[i],xi:xiDeltas[i],total:deltas[i]}));
  // 输赢统计
  room.teams[winTeam].forEach(seat=>room.stats[room.players[seat].id].win++);
  room.teams[loseTeam].forEach(seat=>room.stats[room.players[seat].id].lose++);
  room.players.forEach((p,i)=>{room.scores[p.id]+=deltas[i];});
  queueRoomAccountResults(room,deltas,room.teams[winTeam],room.teams[loseTeam]); // 登录玩家结算分/胜负存账号（游客不存）
  const teamDeltas=room.teams.map(t=>t.reduce((sum,seat)=>sum+deltas[seat],0));
  const teamTotals=room.teams.map(t=>t.reduce((sum,seat)=>sum+room.scores[room.players[seat].id],0));
  room.settlement={finishOrder:room.finishOrder,teamCaptured,teamScore,winTeam,deltas,breakdown,notes,pull,pullBase,teamDeltas,teamTotals,teams:room.teams,
    earlyEnd:opts.earlyEnd?{...opts.earlyEnd,bySeat:opts.bySeat}:null,tailGrab:opts.tailGrab||null,
    xiEvents:room.xiEvents,players:room.players.map(p=>({name:p.name,captured:p.captured,finished:p.finished,total:room.scores[p.id],dealtJokers:p.dealtJokers||0,jokerXi:p.jokerXi||0,xi:room.xiEvents.filter(e=>e.seat===p.seat).reduce((s,e)=>s+e.pts,0),account:!!p.accountKey,stats:room.opts.stats?room.stats[p.id]:undefined}))};
  room.phase='settled';
  room.log.push('本局结算');
}
// 电脑/托管行动
function aiCtx(room,seat){
  const myTeam=teamOf(room,seat);
  const mates=room.players.filter(x=>x.seat!==seat&&!x.finished&&teamOf(room,x.seat)===myTeam);
  const opps=room.players.filter(x=>!x.finished&&teamOf(room,x.seat)!==myTeam);
  const next=room.players[nextActive(room,seat)];
  return {teammateWinning:!!(room.trick&&room.trick.top&&room.trick.winner!==seat&&teamOf(room,room.trick.winner)===myTeam),
    trickPoints:room.trick?room.trick.points:0,
    oppMinCards:opps.length?Math.min(...opps.map(x=>x.hand.length)):99,
    mateCards:mates.length?Math.min(...mates.map(x=>x.hand.length)):99,
    nextOppCards:next&&teamOf(room,next.seat)!==myTeam?next.hand.length:99,
    straight:room.opts.straight,lastSplit:room.opts.lastSplit,decks:room.opts.decks};
}
// 接一手抓尾分选牌（电脑/托管/提示）：必须管上对方最后一手，管上的一手里抓分最大的；
// 管不上或管上也抓不到分（桌面+这手+喜都为0）返回null，电脑就不要（桌面分归上家）；
 // 候选之外补三带/飞机带分牌附件、同点整组，保证分牌尽量一手带走
function tailChoice(room,seat){
  const p=room.players[seat],hand=p.hand;
  const sets=E.candidates(hand,room.opts).map(c=>c.cards);
  const g=E.groupByRank(hand);
  const byPoints=arr=>arr.slice().sort((a,b)=>E.pointValue(b.rank)-E.pointValue(a.rank)||b.rank-a.rank);
  for(const [r,cs] of g){
    for(let k=1;k<=cs.length;k++)sets.push(cs.slice(0,k)); // 同点任意张（单/对/三/炸）
    if(cs.length>=3&&r!==16){const rest=byPoints(hand.filter(c=>c.rank!==r&&c.rank!==16));
      if(rest.length>=1)sets.push([...cs.slice(0,3),rest[0]]);
      if(rest.length>=2)sets.push([...cs.slice(0,3),rest[0],rest[1]]);}
  }
  for(let s0=5;s0<=14;s0++){const core=[];let L=0;
    for(let r=s0;r<=15;r++){if((g.get(r)||[]).length>=3){core.push(...g.get(r).slice(0,3));L++;}else break;
      if(L>=2){const used=new Set(core.map(c=>c.id));
        const rest=byPoints(hand.filter(c=>!used.has(c.id)&&c.rank!==16));
        sets.push([...core,...rest.slice(0,Math.min(rest.length,2*L))]);}}}
  sets.push(hand.slice()); // 一手全出
  const target=room.trick&&room.trick.top&&room.trick.winner!==seat?room.trick.top:null;
  let best=null;
  for(const cs of sets){if(!cs.length)continue;
    const t=E.choosePlayType(hand,cs,target,room.opts);if(!t)continue;
    if(target&&!E.beats(t,target))continue; // 管不上不算抓到
    const pts=cs.reduce((a,c)=>a+E.pointValue(c.rank),0);
    const xi=(room.opts.xi&&t.type==='bomb')?(E.bombXi(room.opts.decks,cs,room.opts.xiMode,room.opts)||{}).pts||0:0;
    const score=pts*100+xi*10+cs.length; // 先比抓分，同分比喜、比张数
    if(!best||score>best.score)best={cards:cs,score,pts};}
  if(!best)return null;
  const desk=room.trick?room.trick.points||0:0;
  return (desk+best.pts>0||best.score>best.pts*100+best.cards.length)?best.cards:null; // 管上也抓不到分就不打
}
function botAct(room){
  const seat=room.turn,p=room.players[seat];
  if(!p||!p.isBot)return; // 真人永不自动行动（托管功能已取消）
  if(room.tailGrab&&room.tailGrab.seat===seat){ // 电脑/托管接尾分：能管上且抓得到分才打，管不上就不要
    const choice=tailChoice(room,seat);
    if(choice){const r=playCards(room,seat,choice.map(c=>c.id));if(!r.error)return;}
    pass(room,seat);return;}
  const target=room.trick.top&&room.trick.winner!==seat?room.trick.top:null;
  const ctx=aiCtx(room,seat);
  // 硬规则：队友赢着只不要，兜底选牌也不许绕过队友保护去炸/压队友
  if(target&&ctx.teammateWinning){pass(room,seat);return;}
  let choice=null;
  try{choice=E.aiChoose(p.hand,target,ctx);}catch(e){console.error('aiChoose',e);}
  if(choice){const r=playCards(room,seat,choice.map(c=>c.id));if(!r.error)return;}
  // 兜底：能不要就不要（AI决定不炸时也走这里，绝不兜底炸出去）；
  // 领出必须出牌，选最小合法一手（炸弹排最后），保证电脑永不卡死
  if(target){const pr=pass(room,seat);if(!pr.error)return;}
  const legal=E.candidates(p.hand,room.opts)
    .filter(c=>(!target||E.beats(c,target))&&E.splitAllowed(p.hand,c.cards,c,room.opts))
    .sort((a,b)=>((a.type==='bomb')-(b.type==='bomb'))||a.rank-b.rank||a.count-b.count);
  if(legal.length){const r=playCards(room,seat,legal[0].cards.map(c=>c.id));if(!r.error)return;}
  const smallest=p.hand.slice().sort((a,b)=>a.rank-b.rank)[0];
  if(smallest)playCards(room,seat,[smallest.id]);
}
function tickRoom(room){
  try{
    if(room.opts.game==='mahjong'){MJ.tick(room);maybeQueueMahjongAccountResults(room);return true;}
    if(room.phase==='cut'){const c=room.players[room.cutter];if(c&&c.isBot){doCut(room,randInt(1000000)/1000000);return true;}return false;}
    if(room.phase==='bao'){const p=room.players[room.turn];
      if(p&&p.isBot){decideBao(room,room.turn,E.shouldBao(p.hand,room.opts.decks,room.opts));return true;}return false;}
    if(room.phase!=='play')return false;
    const p=room.players[room.turn];if(!p||!p.isBot)return false;
    botAct(room);return true;
  }catch(e){console.error('tickRoom',room.code,e);
    // 最后一道兜底：强制推进，避免整局卡死
    try{const cp=room.players[room.turn];if(room.phase==='play'&&cp&&cp.isBot)pass(room,room.turn);}catch(_){} // 兜底只对电脑，真人永不自动不要
    return true;
  }
}
// 卡顿优化：tick没真人电脑行动就不唤醒长轮询。旧版每400ms叫醒4人各重算view+哈希，纯浪费
setInterval(()=>{for(const room of rooms.values()){try{if(tickRoom(room))notifyRoom(room);}catch(e){console.error(e);}}
  // 房间清理：2小时无真人活动删（任何阶段，防刷房占内存）；大厅没真人10分钟删
  const nowMs=Date.now();
  for(const [code,room] of rooms){
    if(nowMs-(room.lastActive||room.createdAt)>2*3600e3)rooms.delete(code);
    else if(room.phase==='lobby'&&!room.players.some(p=>!p.isBot)&&nowMs-room.createdAt>10*60e3)rooms.delete(code);}
  for(const [k,b] of rateBuckets)if(nowMs>=b.reset)rateBuckets.delete(k);
},400);
function avatarHashOf(p){if(!p.avatar)return null;if(p._ahRef===p.avatar&&p._ah)return p._ah;
  p._ahRef=p.avatar;p._ah=crypto.createHash('md5').update(p.avatar).digest('hex').slice(0,10);return p._ah;}
function view(room,playerId,knownAva,evSince){
  const me=room.players.find(p=>p.id===playerId);
  const spec=me?null:(specList(room).find(x=>x.id===playerId)||null);
  const sv=specView(room,spec),watchSeat=sv?sv.watchSeat:null;
  // 显示分离：historyTotal局内=上一局快照、结算后=scores新值；
  // roundCaptured/roundXi是局内分，roundDelta结算前为null（待结算）
  const historyOf=p=>room.phase==='settled'?(room.scores[p.id]||0):((room.historySnapshot&&room.historySnapshot[p.id])??(room.scores[p.id]||0));
  const roundXiOf=p=>(room.xiEvents||[]).filter(e=>e.seat===p.seat).reduce((a,e)=>a+e.pts,0);
  const pointStats=(()=>{const ranks=[5,10,13].map(rank=>{const value=E.pointValue(rank);
    const total=room.pointTotals?room.pointTotals[rank]||0:room.opts.decks*room.opts.players;
    const played=Math.min(total,(room.playedPointCounts||{})[rank]||0);
    return {rank,label:rankLabel(rank),value,played,total,remaining:total-played,
      playedPoints:played*value,remainingPoints:(total-played)*value};});
    return {ranks,playedPoints:ranks.reduce((a,r)=>a+r.playedPoints,0),
      totalPoints:ranks.reduce((a,r)=>a+r.total*r.value,0),
      remainingPoints:ranks.reduce((a,r)=>a+r.remainingPoints,0),
      deskPoints:room.trick?room.trick.points||0:0};})();
  return {code:room.code,opts:room.opts,phase:room.phase,round:room.round,turn:room.turn,actionSeq:room.actionSeq||0,cutter:(room.cutter??null),
    ming:room.ming,cutMing:(room.phase==='cut'&&room.ming)?{index:room.cutMingIndex??null,rank:room.ming.rank,suit:room.ming.suit,joker:room.ming.joker||null}:null,cutPos:(room.cutPos??null),banker:room.banker,teams:room.teams,log:room.log.slice(-1),events:(evSince==null?(room.events||[]).slice(-8):(room.events||[]).filter(e=>e.seq>evSince).slice(-12)),eventSeq:room.eventSeq||0,
    trick:room.trick?{winner:room.trick.winner,points:room.trick.points,lastAction:room.trick.lastAction||null,
      passes:(room.trick.passSeats||[]).slice(),
      // 本轮内没不要的人最近一手保留显示；谁点了不要，他自己之前那手隐藏、只留“不要”标记。
      // 本轮结束新一轮领出时随trick重置清掉，不跨轮
      plays:(()=>{const passed=new Set(room.trick.passSeats||[]);const m=new Map();
        for(const pl of room.trick.plays||[])if(!passed.has(pl.seat))m.set(pl.seat,{seat:pl.seat,cards:pl.cards,type:pl.type});
        return [...m.values()].sort((a,b)=>a.seat-b.seat);})()}:null,
    settlement:room.settlement,tailGrab:room.tailGrab||null,pointStats,dissolve:room.dissolve?{byName:room.dissolve.byName,agreedNames:room.players.filter(x=>room.dissolve.agreed.includes(x.id)).map(x=>x.name),total:room.players.filter(x=>!x.isBot).length,myAgreed:!!(me&&room.dissolve.agreed.includes(me.id))}:null,dissolveResult:room.dissolveResult||null,mj:room.opts.game==='mahjong'?MJ.viewMj(room,playerId,spec?{watchSeat}:null):null,mySeat:me?me.seat:(watchSeat!=null?watchSeat:0),isHost:!spec&&room.hostId===playerId,spectator:sv,spectators:specList(room).map(x=>({name:x.name})),
    // 局内喜分明细（已打出+王喜；未打出的剩余喜结算才算，不提前暴露手牌）
    xiEvents:(room.xiEvents||[]).map(e=>({...e})),
    pull:40+(room.opts.decks-2)*20,
    earlyEnd:earlyEndInfo(room), // 达到包赢+对方过半干线才有值，前端只给赢队出按钮
    // 局内只算队伍分：队伍局内分=队伍抓分±拉分，但拉分要等下游定了才算——
    // 上游刚出完、下游未定时不能提前±拉分（队友最后下游是上下游同队不拉分，
    // 提前算会看着像已经拉了分）。只有下游不可能与上游同队（剩余全是对方）
    // 才确定拉分；剩余全是上游队则确定不拉；其余待定暂计0。
    // 结算后按settlement实际拉分，上游下游同队为0。个人抓分只作参考。
    teamInfo:room.teams?room.teams.map((t,ti)=>{const cap=t.reduce((sum,seat)=>sum+room.players[seat].captured,0);
      const pullBase=40+(room.opts.decks-2)*20;
      const upSeat=room.finishOrder&&room.finishOrder.length?room.finishOrder[0]:null;
      const upTeam=upSeat==null?-1:room.teams.findIndex(x=>x.includes(upSeat));
      const remainSeats=room.players.filter(p=>!p.finished).map(p=>p.seat);
      const pullState=(room.phase==='settled'&&room.settlement)?(room.settlement.pull>0?'yes':'no')
        :(upTeam<0||!remainSeats.length?'pending'
        :remainSeats.every(s=>room.teams.findIndex(x=>x.includes(s))!==upTeam)?'yes'
        :remainSeats.every(s=>room.teams.findIndex(x=>x.includes(s))===upTeam)?'no':'pending');
      const pullAdj=(room.phase==='settled'&&room.settlement)?(ti===upTeam?room.settlement.pull:-room.settlement.pull)
        :(pullState==='yes'?(ti===upTeam?pullBase:-pullBase):0);
      return {seats:t,names:t.map(seat=>room.players[seat].name),
      captured:cap,roundCaptured:cap,pull:pullBase,pullAdj,pullState,roundScore:cap+pullAdj,upstreamTeam:upTeam,
      xi:t.reduce((sum,seat)=>sum+roundXiOf(room.players[seat]),0),
      roundXi:t.reduce((sum,seat)=>sum+roundXiOf(room.players[seat]),0),
      roundDelta:(room.phase==='settled'&&room.settlement&&room.settlement.teamDeltas)?room.settlement.teamDeltas[room.teams.indexOf(t)]:null,
      jokers:t.reduce((sum,seat)=>sum+room.players[seat].hand.filter(c=>c.rank===16).length,0),
      total:t.reduce((sum,seat)=>sum+historyOf(room.players[seat]),0),
      historyTotal:t.reduce((sum,seat)=>sum+historyOf(room.players[seat]),0)};}):null,
    players:room.players.map(p=>{const ah=avatarHashOf(p);return {name:p.name,isBot:p.isBot,seat:p.seat,ready:!!p.ready,host:room.hostId===p.id,account:!!p.accountKey,character:p.character||'f',outfit:validOutfit(p.outfit),title:validTitle(p.title),avatar:(knownAva&&ah&&knownAva.has(ah))?null:(p.avatar||null),avatarHash:ah,
      handCount:(room.opts.showRemain||p.id===playerId||(spec&&watchSeat===p.seat))?p.hand.length:null,
      // 王明摆：发牌后每人当前手里王数+抓到的王数+已算王喜，所有人可见，不受余牌开关影响
      jokers:(room.phase==='lobby'||room.phase==='cut')?null:p.hand.filter(c=>c.rank===16).length,
      dealtJokers:(room.phase==='lobby'||room.phase==='cut')?null:(p.dealtJokers||0),
      jokerXi:p.jokerXi||0,
      captured:p.captured,roundCaptured:p.captured,finished:p.finished,auto:p.auto,autoEpoch:p.autoEpoch||0,autoSeq:p.autoSeq||0,
      total:historyOf(p),historyTotal:historyOf(p),
      roundDelta:(room.phase==='settled'&&room.settlement&&room.settlement.deltas)?room.settlement.deltas[p.seat]:null,
      xi:roundXiOf(p),roundXi:roundXiOf(p),
      stats:room.opts.stats?room.stats[p.id]:undefined,
      hand:(p.id===playerId||(spec&&watchSeat===p.seat))?p.hand:undefined};})};
}
function send(res,obj,code=200){const body=JSON.stringify(obj);
  const ae=(res.req&&res.req.headers['accept-encoding'])||'';
  if(body.length>512&&/\bgzip\b/.test(ae)){const gz=zlib.gzipSync(body,{level:1});
    res.writeHead(code,{'Content-Type':'application/json','Content-Encoding':'gzip','Content-Length':gz.length,'Cache-Control':'no-store','Vary':'Accept-Encoding'});return res.end(gz);}
  res.writeHead(code,{'Content-Type':'application/json','Content-Length':Buffer.byteLength(body),'Cache-Control':'no-store'});res.end(body);}
// 状态版本号：view去掉头像原文(只留hash)后哈希；无变化长轮询不回全量
function viewVersion(v){return crypto.createHash('md5').update(JSON.stringify(v,(k,val)=>k==='avatar'||k==='events'?null:val)).digest('hex').slice(0,12);}
function stripKnownAvatars(v,known){(v.players||[]).forEach(p=>{if(p.avatarHash&&known.has(p.avatarHash))p.avatar=null;});return v;}
function viewResp(room,pid,knownAva){const v=view(room,pid,knownAva);return {view:v,v:viewVersion(v)};}
function body(req){return new Promise(r=>{let d='',size=0,tooLarge=false;
  req.on('data',c=>{size+=c.length;if(size>128*1024){tooLarge=true;d='';return;}d+=c;}); // 请求体上限128KB（头像最大约70KB够用）
  req.on('end',()=>{if(tooLarge)return r({__tooLarge:true});try{r(JSON.parse(d||'{}'));}catch{r({});}});});}
const gzipCache={};
const MIME={'.html':'text/html','.js':'text/javascript','.css':'text/css','.json':'application/json','.svg':'image/svg+xml','.png':'image/png','.webp':'image/webp','.jpg':'image/jpeg','.mp3':'audio/mpeg','.mp4':'video/mp4'};
const server=http.createServer(async(req,res)=>{
  const url=new URL(req.url,'http://x');
  if(url.pathname.startsWith('/api/')){
    const ip=clientIp(req);
    const bucket=url.pathname.startsWith('/api/account/')?'auth'
      :url.pathname==='/api/create'?'create'
      :(url.pathname==='/api/join'||url.pathname==='/api/rejoin')?'join'
      :url.pathname==='/api/state'?'state':'api';
    if(!rateOk(ip,bucket))return send(res,{error:'操作太频繁，稍后再试'},429);
    const b=req.method==='POST'?await body(req):{};
    if(b&&b.__tooLarge)return send(res,{error:'请求太大了'},413);
    if(url.pathname.startsWith('/api/account/'))return handleAccountApi(res,url,b);
    const room=rooms.get(b.code||url.searchParams.get('code'));if(room)room.lastActive=Date.now();
    const knownAva=new Set(String(b._ava||'').split(',').filter(Boolean)); // 客户端已缓存的头像hash，响应不再重发头像原文
    if(req.method==='POST'&&room)res.on('finish',()=>notifyRoom(room)); // 任何动作完成立刻唤醒其他人长轮询
    if(url.pathname==='/api/create'){
      if(rooms.size>=MAX_ROOMS)return send(res,{error:'房间太多，稍后再试'},429);
      let account=null;
      try{account=await resolveAccountForRoom(b);}
      catch(e){return send(res,{error:e.status?e.message:'账号服务暂不可用，稍后再试'},e.status||503);}
      const r=newRoom(b.name,b.opts||{});const p=addPlayer(r,b.name,false,b.avatar,b.character,b.outfit,isOwnerReq(b),account,b.title);r.hostId=p.id;
      return send(res,{code:r.code,playerId:p.id,...viewResp(r,p.id,knownAva)});
    }
    if(!room)return send(res,{error:'房间不存在'},404);
    if(url.pathname==='/api/join'){
      if(b.spectate){ // 观战加入：不占座位，中途也能进，每局选一家看
        if(specList(room).length>=20)return send(res,{error:'观战人数已满'},400);
        const sp=addSpectator(room,b.name,b.avatar,ip);
        return send(res,{code:room.code,playerId:sp.id,spectator:true,...viewResp(room,sp.id,knownAva)});}
      if(room.players.filter(p=>!p.isBot).length>=room.opts.players)return send(res,{error:'房间已满，可观战加入'},400);
      let account=null;
      try{account=await resolveAccountForRoom(b);}
      catch(e){return send(res,{error:e.status?e.message:'账号服务暂不可用，稍后再试'},e.status||503);}
      if(account&&room.players.some(x=>x.accountKey===account.key))
        return send(res,{error:'该账号已在本房间，不能重复加入'},400); // 同账号一房一座，防重复计分
      // 顶替电脑
      const botIdx=room.players.findIndex(p=>p.isBot);
      let p;
      if(botIdx>=0&&(room.phase!=='lobby'||room.players.length>=room.opts.players)){p=room.players[botIdx];p.isBot=false;p.auto=false;p.autoEpoch=(p.autoEpoch||0)+1;p.autoSeq=0;p.ready=false;p.name=cleanName(b.name);p.avatar=validAvatar(b.avatar);p.character=validCharacter(b.character);p.ownerUnlocked=isOwnerReq(b);p.outfit=gatedOutfit(b,b.outfit);p.title=validTitle(b.title);p.id=uid();room.scores[p.id]=0;room.historySnapshot[p.id]=0;room.stats[p.id]={win:0,lose:0};bindAccountToPlayer(room,p,account);}
      else if(room.players.length<room.opts.players)p=addPlayer(room,b.name,false,b.avatar,b.character,b.outfit,isOwnerReq(b),account,b.title);
      else return send(res,{error:'房间已满'},400);
      return send(res,{code:room.code,playerId:p.id,...viewResp(room,p.id,knownAva)});
    }
    if(url.pathname==='/api/rejoin'){
      const sp=specList(room).find(x=>x.id===b.playerId);
      if(sp){sp.connected=true;sp.lastSeen=Date.now();
        return send(res,{code:room.code,playerId:sp.id,spectator:true,...viewResp(room,sp.id,knownAva)});}
      const p=room.players.find(x=>x.id===b.playerId&&!x.isBot);
      if(!p)return send(res,{error:'对局已结束或已退出'},404);
      p.connected=true;p.lastSeen=Date.now();p.auto=false;p.autoEpoch=(p.autoEpoch||0)+1;p.autoSeq=0;if(b.avatar!==undefined) // 重进取消托管+版本+1：重进前迟到的开托管请求过期拒绝，防残留自动不要
      p.avatar=validAvatar(b.avatar);if(b.character!==undefined)p.character=validCharacter(b.character);p.ownerUnlocked=isOwnerReq(b);p.outfit=gatedOutfit(b,b.outfit!==undefined?b.outfit:p.outfit);if(b.title!==undefined)p.title=validTitle(b.title);
      if(b.accountToken&&room.phase==='lobby'&&room.round===0){ // 开局前重进：补绑账号/刷新历史总分；token失效不挡重进
        try{const account=await accountFromToken(b.accountToken);
          if(account&&(!p.accountKey||p.accountKey===account.key)&&
             !room.players.some(x=>x!==p&&x.accountKey===account.key))bindAccountToPlayer(room,p,account);}
        catch(e){/* 账号服务不可用不挡牌局 */}}
      return send(res,{code:room.code,playerId:p.id,...viewResp(room,p.id,knownAva)});
    }
    const me=room.players.find(p=>p.id===b.playerId);
    if(url.pathname==='/api/state'){const pid=url.searchParams.get('playerId');
      const who=pid?(room.players.find(p=>p.id===pid)||specList(room).find(x=>x.id===pid)):null;
      if(!who)return send(res,{error:'不在房间里'},403); // 没有效playerId/观战id不给看牌局
      who.connected=true;who.lastSeen=Date.now();
      const known=new Set((url.searchParams.get('ava')||'').split(',').filter(Boolean));
      const clientV=url.searchParams.get('v')||'';
      const evRaw=url.searchParams.get('ev');const evSince=evRaw==null||evRaw===''?null:+evRaw;const cur=()=>{const v=view(room,pid,null,evSince);return {v,ver:viewVersion(v)};};
      let {v,ver}=cur();
      if(clientV&&clientV===ver&&url.searchParams.get('wait')==='1'){
        // 长轮询：状态没变就挂住(最多15秒)，一变立刻返回；避免900ms全量轮询堆积
        const deadline=Date.now()+15000;
        while(ver===clientV&&Date.now()<deadline&&!res.destroyed){
          await new Promise(done=>{let settled=false;const fin=()=>{if(settled)return;settled=true;clearTimeout(to);if(room._waiters)room._waiters.delete(fin);done();};
            const to=setTimeout(fin,5000); // 兜底5秒复查,防漏唤醒;真变化靠notify立刻唤醒
            (room._waiters=room._waiters||new Set()).add(fin);req.on('close',fin);});
          const c=cur();v=c.v;ver=c.ver;}
        if(res.writableEnded||res.destroyed)return;
        if(ver===clientV)return send(res,{same:true,v:ver});
      }else if(clientV&&clientV===ver)return send(res,{same:true,v:ver});
      return send(res,{view:stripKnownAvatars(v,known),v:ver});}
    const spec=me?null:specList(room).find(x=>x.id===b.playerId);
    if(spec){ // 观战者只能选看哪家和退出，其余操作一律拒绝，不影响牌局
      spec.connected=true;spec.lastSeen=Date.now();
      if(url.pathname==='/api/watch'){
        if(room.phase==='lobby'||room.phase==='settled')
          return send(res,{error:'开局后选看哪家',...viewResp(room,spec.id,knownAva)},400);
        if(spec.watchRound===room.round&&spec.watchSeat!=null)
          return send(res,{error:'本局已选定，不能换家',...viewResp(room,spec.id,knownAva)},400);
        const seat=+b.seat;
        if(!Number.isInteger(seat)||seat<0||seat>=room.players.length)
          return send(res,{error:'没有这个玩家',...viewResp(room,spec.id,knownAva)},400);
        spec.watchSeat=seat;spec.watchId=room.players[seat].id;spec.watchRound=room.round;
        if(spec.ip){room.specLocks=room.specLocks||{};room.specLocks[spec.ip]={round:room.round,watchSeat:seat,watchId:spec.watchId};} // 同IP本局锁这家，退出重进也不能换
        return send(res,viewResp(room,spec.id,knownAva));}
      if(url.pathname==='/api/leave'){
        if(spec.ip&&room.specLocks&&room.specLocks[spec.ip]&&room.specLocks[spec.ip].round===room.round)
          room.specLocks[spec.ip].left=true; // 退出后同IP同局重进锁回这家，不能换家看别人手牌
        room.spectators=specList(room).filter(x=>x.id!==spec.id);
        return send(res,{ok:true});}
      return send(res,{error:'观战中不能操作',...viewResp(room,spec.id,knownAva)},403);}
    if(!me)return send(res,{error:'不在房间里'},403);
    if(url.pathname==='/api/ready'){
      if(room.phase!=='lobby')return send(res,{error:'已开局，不能改准备状态',...viewResp(room,me.id,knownAva)},400);
      me.ready=!!b.ready; // 只能改自己（me由playerId定位），别人状态改不了
      tryStartReady(room);
      return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/title'){me.title=validTitle(b.title);return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/character'){ // 准备界面未准备时换角色，只能改自己，同步全房
      if(room.phase!=='lobby')return send(res,{error:'已开局，不能换角色',...viewResp(room,me.id,knownAva)},400);
      if(me.ready)return send(res,{error:'已准备，先取消准备再换角色',...viewResp(room,me.id,knownAva)},400);
      if(b.character!==undefined)me.character=validCharacter(b.character);
      me.ownerUnlocked=isOwnerReq(b);me.outfit=gatedOutfit(b,b.outfit!==undefined?b.outfit:me.outfit);
      return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/start'){
      if(room.phase!=='lobby')return send(res,{error:'已开局，不能重复开局',...viewResp(room,me.id,knownAva)},400);
      if(room.opts.game==='mahjong'){ // 麻将沿用房主开局（入口暂关，规则不动）
        if(room.hostId!==me.id)return send(res,{error:'只有房主能开局'},403);
        startRound(room);return send(res,viewResp(room,me.id,knownAva));}
      // 炸弹旧版客户端兼容：点“开局”=自己准备，全真人准备才真开
      me.ready=true;tryStartReady(room);return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/cut'){if(room.phase==='cut'&&room.cutter===me.seat)doCut(room,typeof b.pos==='number'?b.pos:undefined);
      return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/bao'){decideBao(room,me.seat,!!b.want);return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/play'){
      if(b.seq!=null&&b.seq!==(room.actionSeq||0))return send(res,{error:'这手已过期，刷新再出',...viewResp(room,me.id,knownAva)},409);
      const r=playCards(room,me.seat,b.cardIds||[],b.splitType);
      return send(res,r.error?{error:r.error,...viewResp(room,me.id,knownAva)}:viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/pass'){
      if(b.seq==null||b.seq!==(room.actionSeq||0))return send(res,{error:'这手已过期，刷新再点',...viewResp(room,me.id,knownAva)},409); // 不要必须带回合号：无号/旧号的迟到重复请求一律拒绝，防弱网重复不要
      const r=pass(room,me.seat);
      return send(res,r.error?{error:r.error,...viewResp(room,me.id,knownAva)}:viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/mj'){const r=room.opts.game==='mahjong'?MJ.act(room,me.seat,b.action,typeof b.tile==='number'?b.tile:undefined):{error:'不是麻将房间'};
      maybeQueueMahjongAccountResults(room);
      return send(res,r.error?{error:r.error,...viewResp(room,me.id,knownAva)}:viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/earlyEnd'){const r=earlyEnd(room,me.seat);
      return send(res,r.error?{error:r.error,...viewResp(room,me.id,knownAva)}:viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/hint'){
      const target=room.trick&&room.trick.top&&room.trick.winner!==me.seat?room.trick.top:null;
      const choice=(room.tailGrab&&room.tailGrab.seat===me.seat)?tailChoice(room,me.seat)
        :room.teams?E.aiChoose(me.hand,target,aiCtx(room,me.seat)):E.aiChoose(me.hand,target,{straight:room.opts.straight,lastSplit:room.opts.lastSplit,decks:room.opts.decks});
      return send(res,{cardIds:choice?choice.map(c=>c.id):[],seq:room.actionSeq||0});} // 带回合号：弱网迟到的提示前端按号丢弃，不污染下一手选牌
    if(url.pathname==='/api/auto'){me.auto=false;return send(res,{error:'托管功能已取消',...viewResp(room,me.id,knownAva)},410);}
    if(url.pathname==='/api/addbot'){
      if(room.hostId!==me.id)return send(res,{error:'只有房主能加电脑'},403);
      if(room.phase!=='lobby')return send(res,{error:'已开局，电脑会自动补位'},400);
      if(room.players.length>=room.opts.players)return send(res,{error:'人数已满'},400);
      addPlayer(room,nextBotName(room),true);
      room.players.forEach((x,i)=>x.seat=i);
      return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/dissolve'){
      // 解散投票：对局中不能直接退出；发起后全部真人同意才解散回大厅，有人拒绝取消
      if(room.phase==='lobby')return send(res,{error:'准备界面可直接退出',...viewResp(room,me.id,knownAva)},400);
      const humans=room.players.filter(x=>!x.isBot);
      if(b.action==='reject'){
        if(!room.dissolve)return send(res,{error:'没有进行中的解散投票',...viewResp(room,me.id,knownAva)},400);
        room.dissolve=null;room.dissolveResult={status:'rejected',byName:me.name,at:Date.now()};
        room.log.push(`${me.name}拒绝解散，投票取消`);
        return send(res,viewResp(room,me.id,knownAva));}
      if(b.action!=='start'&&b.action!=='agree')return send(res,{error:'未知投票动作',...viewResp(room,me.id,knownAva)},400);
      if(!room.dissolve){room.dissolve={by:me.id,byName:me.name,agreed:[],at:Date.now()};room.dissolveResult=null;room.log.push(`${me.name}发起解散投票`);}
      if(!room.dissolve.agreed.includes(me.id))room.dissolve.agreed.push(me.id);
      if(humans.every(x=>room.dissolve.agreed.includes(x.id))){rooms.delete(room.code);return send(res,{ok:true,dissolved:true});}
      return send(res,viewResp(room,me.id,knownAva));}
    if(url.pathname==='/api/leave'){
      // 准备界面直接移除；已结算回大厅座位转电脑；对局中不能退出，只能解散投票
      if(room.phase!=='lobby'&&room.phase!=='settled')
        return send(res,{error:'对局中不能退出，只能发起解散投票',...viewResp(room,me.id,knownAva)},403);
      if(room.phase==='lobby'){
        room.players=room.players.filter(x=>x.id!==me.id);
        room.players.forEach((x,i)=>x.seat=i);
        if(room.hostId===me.id){const h=room.players.find(x=>!x.isBot);room.hostId=h?h.id:null;}
        if(!room.players.some(x=>!x.isBot))rooms.delete(room.code);
        else tryStartReady(room); // 未准备的人走了，剩下全准备就直接开局
      }else{
        const oldId=me.id;me.isBot=true;me.auto=true;me.ready=true;me.connected=false;me.id=uid();
        room.scores[me.id]=room.scores[oldId]||0;room.historySnapshot[me.id]=(room.historySnapshot&&room.historySnapshot[oldId])??room.scores[me.id];room.stats[me.id]=room.stats[oldId]||{win:0,lose:0};
        if(room.hostId===oldId){const h=room.players.find(x=>!x.isBot);room.hostId=h?h.id:null;}
        room.log.push(`${me.name}退出，电脑接替`);
      }
      return send(res,{ok:true});}
    if(url.pathname==='/api/next'){
      if(room.phase==='settled'&&room.opts.rounds>0&&room.round>=room.opts.rounds)
        return send(res,{error:`已打满${room.opts.rounds}局`,...viewResp(room,me.id,knownAva)});
      if(room.phase==='settled'){maybeQueueMahjongAccountResults(room);startRound(room);}return send(res,viewResp(room,me.id,knownAva));}
    return send(res,{error:'未知接口'},404);
  }
  // 静态文件：只serve public目录；扁平部署（文件在根目录）只白名单前端文件，server/engine/test等源码不外发
  let rel=url.pathname==='/'?'/index.html':url.pathname;
  try{rel=decodeURIComponent(rel);}catch(e){res.writeHead(400);return res.end('bad request');}
  const pubRoot=path.join(__dirname,'public');
  let fp=path.join(pubRoot,'.'+rel);
  if(!(fp.startsWith(pubRoot+path.sep)&&fs.existsSync(fp)&&fs.statSync(fp).isFile())){
    const FLAT_OK=new Set(['index.html','voice.js','mjtiles.js','cards.webp','table-bg.webp','hall-closeup.webp','lobby-art.webp','lobby-illustration.webp','lobby-clean.webp','deck2.webp','deck3.webp','deck4.webp','deck6.webp',...['J','Q','K'].flatMap(r=>['S','H','D','C'].map(s=>`court-${r}${s}.svg`)),'joker-magician.webp',...OUTFITS.map(o=>`bg-${o}.webp`),'char-f.webp','char-m.webp',...['f','m'].flatMap(g=>OUTFITS.flatMap(o=>[`char-${g}-${o}.webp`,`card-${g}-${o}.webp`,`entr-${g}-${o}.webp`])),'lobby-bgm.mp3','table-bgm.mp3','sw.js','manifest.json','icon.svg','icon-192.png','icon-512.png','apple-touch-icon.png',
      'splash-1179x2556.png','splash-1290x2796.png','splash-2556x1179.png','splash-2796x1290.png']);
    const baseName=path.basename(rel);
    fp=(rel==='/'+baseName&&FLAT_OK.has(baseName))?path.join(__dirname,baseName):null;
    if(!fp||!fs.existsSync(fp)){res.writeHead(404);return res.end('not found');}}
  const st=fs.statSync(fp),etag='"'+st.size+'-'+Math.floor(st.mtimeMs)+'"';
  const base=path.basename(fp);
  const cache=(base==='index.html'||base==='sw.js'||base==='manifest.json')?'no-cache':(base==='voice.js'||base==='mjtiles.js'||base==='cards.webp'||base==='table-bg.webp'||base.startsWith('char-')||base.startsWith('card-')||base.startsWith('bg-')||base==='lobby-art.webp'||base==='lobby-illustration.webp'||base==='lobby-clean.webp'||base.startsWith('entr-')||base==='lobby-bgm.mp3'||base==='table-bgm.mp3')?'public, max-age=604800':'public, max-age=86400';
  if(req.headers['if-none-match']===etag){res.writeHead(304,{'ETag':etag,'Cache-Control':cache});return res.end();}
  const type=MIME[path.extname(fp)]||'application/octet-stream';
  const ae=req.headers['accept-encoding']||'';
  if(/text|json|svg|javascript/.test(type)&&/\b(br|gzip)\b/.test(ae)){
    const enc=/\bbr\b/.test(ae)?'br':'gzip';const key=fp+'|'+enc;
    if(!gzipCache[key]||gzipCache[key].etag!==etag){const raw=fs.readFileSync(fp);
      gzipCache[key]={etag,buf:enc==='br'?zlib.brotliCompressSync(raw,{params:{[zlib.constants.BROTLI_PARAM_QUALITY]:5}}):zlib.gzipSync(raw,{level:9})};}
    const gz=gzipCache[key].buf;
    res.writeHead(200,{'Content-Type':type,'Content-Encoding':enc,'Content-Length':gz.length,'ETag':etag,'Cache-Control':cache,'Vary':'Accept-Encoding'});
    return res.end(gz);}
  const range=req.headers.range&&/^bytes=(\d*)-(\d*)$/.exec(req.headers.range);
  if(range&&(range[1]||range[2])){
    let start=range[1]?+range[1]:0,end=range[2]?+range[2]:st.size-1;
    if(start>=st.size){res.writeHead(416,{'Content-Range':'bytes */'+st.size});return res.end();}
    end=Math.min(end,st.size-1);
    res.writeHead(206,{'Content-Type':type,'Content-Length':end-start+1,'Content-Range':`bytes ${start}-${end}/${st.size}`,'Accept-Ranges':'bytes','ETag':etag,'Cache-Control':cache});
    return fs.createReadStream(fp,{start,end}).pipe(res);}
  res.writeHead(200,{'Content-Type':type,'Content-Length':st.size,'Accept-Ranges':'bytes','ETag':etag,'Cache-Control':cache});
  fs.createReadStream(fp).pipe(res);
});
server.keepAliveTimeout=65000;server.headersTimeout=66000;
if(require.main===module)server.listen(PORT,()=>console.log('新化炸弹 listening on',PORT));
module.exports={server,rooms,newRoom,addPlayer,addSpectator,specList,fillBots,startRound,tryStartReady,doCut,decideBao,playCards,pass,tickRoom,view,sanitizeOpts,aiCtx,settle,earlyEndInfo,earlyEnd,tailChoice,accountStore,flushAccountWrites,maybeQueueMahjongAccountResults,parsePgConn,PgClient};
