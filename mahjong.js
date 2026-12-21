'use strict';
/* 红中麻将引擎（主流规则，用户确认版）
   112张：万/筒/条各36 + 红中4。红中=赖子万能，可替任意牌凑顺/刻/将/七对；
   红中不能碰、不能杠，打出的红中别人不能碰杠胡；4张红中直接胡。
   不能吃，只能碰、杠（明杠/暗杠/补杠，可抢杠胡）；只能自摸胡（不接炮，碰完必须先打一张、不能直接胡）。
   逆时针出牌（下家=座位+1）。白板胡=无红中自摸（不是白板牌，牌里没有白板）：开房可选多抓两鸟（默认，底分不翻倍）或翻倍（底分2→4）；
   抓鸟数开房可选（2/4/6/8，默认6），1/5/9/红中中鸟，每只每家2分。
   杠分：明杠放杠者付3，暗杠三家各付2，补杠三家各付1，荒庄杠分照算。
   牌墙最后留鸟牌不摸；摸完没人胡=荒庄，庄家连庄；谁胡谁坐庄。 */
const HZ=27; // 红中
const tileName=t=>t===HZ?'红中':('一二三四五六七八九'[t%9]+'万筒条'[Math.floor(t/9)]);
const countsOf=hand=>{const c=new Array(28).fill(0);for(const t of hand)c[t]++;return c;};
const isBird=t=>t===HZ||[0,4,8].includes(t%9);

/* ===== 胡牌判定（红中万能） ===== */
function meldsOk(c,w){
  let i=0;while(i<27&&c[i]===0)i++;
  if(i===27)return w%3===0; // 剩下的全是红中，三张一组
  // 刻子：可用1~3张真牌+红中补齐（少用真牌时剩下的真牌可去凑别的组）
  for(let use=Math.min(3,c[i]);use>=1;use--){
    if(w<3-use)continue;
    c[i]-=use;if(meldsOk(c,w-(3-use))){c[i]+=use;return true;}c[i]+=use;
  }
  // 顺子：i可以是顺子的头/中/尾，缺的位可用真牌或红中（红中替低位时如红中+八万+九万）
  for(const start of [i-2,i-1,i]){
    if(start<0||start%9>6||i>start+2)continue;
    const pos=[start,start+1,start+2].filter(p=>p!==i);
    for(let mask=0;mask<4;mask++){ // mask每位=该位置用红中代替真牌
      let need=0;const taken=[];
      pos.forEach((p,k)=>{if((mask>>k)&1||c[p]===0){need++;taken.push(0);}else taken.push(1);});
      if(need>w)continue;
      c[i]--;pos.forEach((p,k)=>c[p]-=taken[k]);
      if(meldsOk(c,w-need)){c[i]++;pos.forEach((p,k)=>c[p]+=taken[k]);return true;}
      c[i]++;pos.forEach((p,k)=>c[p]+=taken[k]);
    }
  }
  return false;
}
function canHu(hand,meldCount){
  const c=countsOf(hand),w=c[HZ];
  if(w>=4)return true; // 四红中直接胡
  if(hand.length!==14-3*meldCount)return false;
  // 七对（无碰杠时）
  if(meldCount===0){
    let pairs=0,singles=0;
    for(let i=0;i<27;i++){pairs+=Math.floor(c[i]/2);singles+=c[i]%2;}
    if(pairs+Math.min(singles,w)+Math.floor(Math.max(0,w-singles)/2)>=7)return true;
  }
  // 标准型：4组+将
  const base=c.slice(0,27);
  for(let i=0;i<27;i++){
    if(base[i]>=2){base[i]-=2;if(meldsOk(base,w))return true;base[i]+=2;}
    if(base[i]===1&&w>=1){base[i]-=1;if(meldsOk(base,w-1))return true;base[i]+=1;}
  }
  if(w>=2&&meldsOk(base,w-2))return true; // 两红中做将
  return false;
}
const huWith=(hand,meldCount,tile)=>canHu(hand.concat([tile]),meldCount);

/* ===== 电脑选牌（启发式：保留对子/刻子/搭子，红中绝不打） ===== */
function handScore(hand,meldCount){
  const c=countsOf(hand);let s=meldCount*14+c[HZ]*9;
  for(let i=0;i<27;i++){
    if(!c[i])continue;
    s+=[0,1,4,8,11][Math.min(4,c[i])];
    const r=i%9;
    if(r<8&&c[i+1])s+=2.2;           // 搭子
    if(r<7&&c[i+2])s+=1.1;           // 隔搭
    if(r===0||r===8)s-=0.4;          // 边张略差
  }
  return s;
}
function botDiscard(hand,meldCount){
  let best=null,bestScore=-1e9;
  for(const t of [...new Set(hand)]){
    if(t===HZ&&hand.length>1)continue; // 红中不打（只剩红中时例外）
    const rest=hand.slice();rest.splice(rest.indexOf(t),1);
    const sc=handScore(rest,meldCount)+(t===HZ?-100:0);
    if(sc>bestScore){bestScore=sc;best=t;}
  }
  return best==null?hand[0]:best;
}
function botWantPeng(hand,meldCount,tile){
  const rest=hand.slice();
  for(let k=0;k<2;k++)rest.splice(rest.indexOf(tile),1);
  const after=handScore(rest,meldCount+1)-2; // 碰后还要打一张
  return after>=handScore(hand,meldCount)-6;
}

/* ===== 牌局状态机（挂在 room.mj 上，room.players/scores 复用炸弹房间） ===== */
// 白板胡（无红中自摸）奖励：extra=多抓两鸟（默认）/ double=底分翻倍；off=旧房间兼容（按翻倍算）
const baiMode=room=>['extra','double','off'].includes(room.opts&&room.opts.baiban)?room.opts.baiban:'extra';
function buildWall(room){
  const wall=[];
  for(let t=0;t<28;t++)for(let k=0;k<4;k++)wall.push(t);
  for(let i=wall.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[wall[i],wall[j]]=[wall[j],wall[i]];}
  return wall;
}
const birdN=room=>[2,4,6,8].includes(room.opts&&room.opts.birds)?room.opts.birds:6;
const baseMul=room=>[1,2,5,10].includes(room.opts&&room.opts.base)?room.opts.base:1; // 底分倍率:胡分/鸟分/杠分全乘
const reserveN=room=>birdN(room)+(baiMode(room)==='extra'?2:0); // 白板胡多抓两鸟，牌墙多留2张
function start(room){
  const dealer=(room.mjDealer==null?0:room.mjDealer);
  const wall=buildWall(room);
  const mj={dealer,wall,hands:[[],[],[],[]],melds:[[],[],[],[]],discards:[[],[],[],[]],
    turn:dealer,phase:'discard',lastDiscard:null,pending:null,gangDelta:[0,0,0,0],
    birds:null,eventSeq:room.mj?room.mj.eventSeq:0,event:null,nextAt:0,drawn:null,justPeng:null};
  for(let s=0;s<4;s++){const n=s===dealer?14:13;for(let k=0;k<n;k++)mj.hands[s].push(wall.pop());mj.hands[s].sort((a,b)=>a-b);}
  room.mj=mj;room.phase='mj';room.settlement=null;
  room.log=[`红中麻将第${room.round}局，${room.players[dealer].name}坐庄`];
  pushEvent(room,'start',dealer,`${room.players[dealer].name}坐庄`);
  return mj;
}
function pushEvent(room,kind,seat,text){
  const mj=room.mj;mj.eventSeq++;mj.event={seq:mj.eventSeq,kind,seat,text};
  room.log.push(text);if(room.log.length>30)room.log.splice(0,room.log.length-30);
}
const nameOf=(room,seat)=>room.players[seat].name;
function gangOptions(mj,seat){
  const c=countsOf(mj.hands[seat]),opts=[];
  for(let t=0;t<27;t++)if(c[t]===4)opts.push({tile:t,kind:'angang'});
  for(const m of mj.melds[seat])if(m.type==='peng'&&c[m.tile]>=1)opts.push({tile:m.tile,kind:'bugang'});
  return opts;
}
function drawTile(room,seat){
  const mj=room.mj;
  if(mj.wall.length<=reserveN(room)){settleHuang(room);return false;}
  const t=mj.wall.pop();mj.hands[seat].push(t);mj.hands[seat].sort((a,b)=>a-b);
  mj.drawn=t;mj.turn=seat;mj.phase='discard';mj.nextAt=Date.now()+650;mj.justPeng=null; // 自摸后才可胡
  return true;
}
function settle(room,winner,huType,payerSeat){
  const mj=room.mj,mode=baiMode(room);
  const noHong=!mj.hands[winner].includes(HZ)&&huType!=='fourhz';
  const baiban=noHong&&huType==='zimo'; // 白板胡=无红中自摸
  const extraBirds=baiban&&mode==='extra'?2:0; // 多抓两鸟（底分不翻倍）
  const birds=mj.wall.slice(-(birdN(room)+extraBirds));
  mj.birds=birds;
  const birdCount=birds.filter(isBird).length;
  // 翻倍选项：白板胡底分2→4；抢杠无红中照旧翻倍；多抓两鸟选项底分不翻
  const base=(noHong&&!(baiban&&mode==='extra'))?4:2, per=(base+birdCount*2)*baseMul(room);
  const huDelta=[0,0,0,0];
  if(huType==='qiang'){huDelta[winner]+=per*3;huDelta[payerSeat]-=per*3;}
  else for(let s=0;s<4;s++){if(s===winner)huDelta[s]+=per*3;else huDelta[s]-=per;}
  finish(room,{game:'mahjong',winner,huType,noHong,baiban,birds,birdCount,extraBirds,baibanMode:mode,huDelta,baseMul:baseMul(room),
    text:`${nameOf(room,winner)}${huType==='fourhz'?'四红中胡':huType==='qiang'?'抢杠胡':baiban?'白板胡（无红中自摸）':'自摸胡'}${baiban?(extraBirds?'，多抓两鸟':'，翻倍'):noHong?'（无红中翻倍）':''}，中${birdCount}只鸟${baseMul(room)>1?'，底分×'+baseMul(room):''}`});
  room.mjDealer=winner; // 谁胡谁坐庄
}
function settleHuang(room){
  finish(room,{game:'mahjong',winner:-1,huType:'huang',noHong:false,birds:null,birdCount:0,
    huDelta:[0,0,0,0],text:'荒庄，杠分照算，庄家连庄'});
  room.mjDealer=room.mj.dealer;
}
function finish(room,st){
  const mj=room.mj;
  st.gangDelta=mj.gangDelta.slice();
  st.deltas=st.huDelta.map((v,i)=>v+mj.gangDelta[i]);
  room.players.forEach((p,i)=>{room.scores[p.id]=(room.scores[p.id]||0)+st.deltas[i];});
  room.settlement=st;room.phase='settled';mj.phase='settled';mj.pending=null;
  pushEvent(room,'hu',st.winner,st.text);
}
function doHu(room,seat){
  const mj=room.mj;
  const four=mj.hands[seat].filter(t=>t===HZ).length>=4;
  settle(room,seat,four?'fourhz':'zimo',null);
}
function doGangSelf(room,seat,tile,kind){
  const mj=room.mj,hand=mj.hands[seat];
  if(kind==='angang'){
    for(let k=0;k<4;k++)hand.splice(hand.indexOf(tile),1);
    mj.melds[seat].push({type:'angang',tile});
    for(let s=0;s<4;s++)mj.gangDelta[s]+=(s===seat?6:-2)*baseMul(room);
    pushEvent(room,'gang',seat,`${nameOf(room,seat)}暗杠${tileName(tile)}`);
    drawTile(room,seat);return {};
  }
  // 补杠：先问抢杠
  const robbers=[0,1,2,3].filter(s=>s!==seat&&huWith(mj.hands[s],mj.melds[s].length,tile));
  const human=robbers.find(s=>!room.players[s].isBot&&!room.players[s].auto);
  if(human!=null){
    mj.pending={type:'qiang',tile,from:seat,eligible:robbers,waiting:human};
    mj.phase='claim';return {};
  }
  if(robbers.length){ // 电脑抢杠
    const w=robbers[0];mj.hands[w].push(tile);
    pushEvent(room,'qiang',w,`${nameOf(room,w)}抢杠胡${tileName(tile)}`);
    settle(room,w,'qiang',seat);return {};
  }
  return completeBugang(room,seat,tile);
}
function completeBugang(room,seat,tile){
  const mj=room.mj,hand=mj.hands[seat];
  hand.splice(hand.indexOf(tile),1);
  const m=mj.melds[seat].find(x=>x.type==='peng'&&x.tile===tile);if(m)m.type='bugang';
  for(let s=0;s<4;s++)mj.gangDelta[s]+=(s===seat?3:-1)*baseMul(room);
  pushEvent(room,'gang',seat,`${nameOf(room,seat)}补杠${tileName(tile)}`);
  drawTile(room,seat);return {};
}
function doDiscard(room,seat,tile){
  const mj=room.mj,hand=mj.hands[seat];
  const idx=hand.indexOf(tile);if(idx<0)return{error:'没有这张牌'};
  hand.splice(idx,1);mj.discards[seat].push(tile);
  mj.lastDiscard={seat,tile};mj.drawn=null;mj.justPeng=null;
  pushEvent(room,'discard',seat,`${nameOf(room,seat)}打${tileName(tile)}`);
  // 碰/杠判定（红中不能碰杠）
  if(tile!==HZ){ // 红中不能碰杠
    const elig=[];
    for(let s=0;s<4;s++){if(s===seat)continue;const c=countsOf(mj.hands[s])[tile];
      if(c>=3)elig.push({seat:s,gang:true,peng:true});
      else if(c===2)elig.push({seat:s,gang:false,peng:true});}
    if(elig.length){
      const human=elig.find(e=>!room.players[e.seat].isBot&&!room.players[e.seat].auto);
      if(human){mj.pending={type:'claim',tile,from:seat,eligible:elig,waiting:human.seat};mj.phase='claim';return{};}
      // 电脑决定（杠优先）
      const g=elig.find(e=>e.gang);
      if(g)return doClaimGang(room,g.seat,tile,seat);
      const p=elig[0];
      if(botWantPeng(mj.hands[p.seat],mj.melds[p.seat].length,tile))return doPeng(room,p.seat,tile,seat);
    }
  }
  drawTile(room,(seat+1)%4); // 逆时针下家摸牌
  return {};
}
function takeDiscard(mj,from,tile){
  const d=mj.discards[from];const i=d.lastIndexOf(tile);if(i>=0)d.splice(i,1);
}
function doPeng(room,seat,tile,from){
  const mj=room.mj,hand=mj.hands[seat];
  for(let k=0;k<2;k++)hand.splice(hand.indexOf(tile),1);
  takeDiscard(mj,from,tile);
  mj.melds[seat].push({type:'peng',tile});
  mj.turn=seat;mj.phase='discard';mj.pending=null;mj.drawn=null;mj.nextAt=Date.now()+650;
  mj.justPeng=seat; // 碰完必须先打一张：碰的牌是别人打的，直接胡等于接炮，本玩法只能自摸
  pushEvent(room,'peng',seat,`${nameOf(room,seat)}碰${tileName(tile)}`);
  return {};
}
function doClaimGang(room,seat,tile,from){
  const mj=room.mj,hand=mj.hands[seat];
  for(let k=0;k<3;k++)hand.splice(hand.indexOf(tile),1);
  takeDiscard(mj,from,tile);
  mj.melds[seat].push({type:'gang',tile});
  mj.gangDelta[seat]+=3*baseMul(room);mj.gangDelta[from]-=3*baseMul(room);
  mj.pending=null;
  pushEvent(room,'gang',seat,`${nameOf(room,seat)}杠${tileName(tile)}`);
  drawTile(room,seat);return {};
}
/* 人类/托管动作入口 */
function act(room,seat,action,tile){
  const mj=room.mj;if(!mj||room.phase!=='mj')return{error:'不在麻将对局中'};
  if(mj.phase==='claim'&&mj.pending){
    const p=mj.pending;
    if(p.waiting!==seat)return{error:'还没轮到你决定'};
    if(action==='pass'){
      mj.pending=null;
      if(p.type==='qiang'){ // 不抢，补杠完成（电脑也不抢：人类优先问过）
        const botRob=p.eligible.find(s=>s!==seat);
        if(botRob!=null){mj.hands[botRob].push(p.tile);
          pushEvent(room,'qiang',botRob,`${nameOf(room,botRob)}抢杠胡${tileName(p.tile)}`);
          settle(room,botRob,'qiang',p.from);return{};}
        return completeBugang(room,p.from,p.tile);
      }
      // 不碰不杠：看电脑要不要
      const rest=p.eligible.filter(e=>e.seat!==seat);
      const g=rest.find(e=>e.gang);if(g)return doClaimGang(room,g.seat,p.tile,p.from);
      if(rest.length&&botWantPeng(mj.hands[rest[0].seat],mj.melds[rest[0].seat].length,p.tile))
        return doPeng(room,rest[0].seat,p.tile,p.from);
      drawTile(room,(p.from+1)%4);return {};
    }
    if(p.type==='qiang'&&action==='hu'){
      mj.pending=null;mj.hands[seat].push(p.tile);
      pushEvent(room,'qiang',seat,`${nameOf(room,seat)}抢杠胡${tileName(p.tile)}`);
      settle(room,seat,'qiang',p.from);return {};
    }
    if(p.type==='claim'&&action==='peng')return doPeng(room,seat,p.tile,p.from);
    if(p.type==='claim'&&action==='gang')return doClaimGang(room,seat,p.tile,p.from);
    return{error:'这个动作现在不能做'};
  }
  if(mj.phase!=='discard'||mj.turn!==seat)return{error:'还没轮到你'};
  if(action==='hu'){
    if(mj.justPeng===seat)return{error:'碰完不能直接胡，要先打一张，等自己摸牌胡'};
    if(!canHu(mj.hands[seat],mj.melds[seat].length))return{error:'还没胡'};
    doHu(room,seat);return {};
  }
  if(action==='gang'){
    const opt=gangOptions(mj,seat).find(o=>o.tile===tile);
    if(!opt)return{error:'不能杠这张'};
    return doGangSelf(room,seat,tile,opt.kind);
  }
  if(action==='discard')return doDiscard(room,seat,tile);
  return{error:'未知动作'};
}
/* 电脑/托管推进（server tick 调用；nextAt 控制节奏，人类能看清） */
function tick(room,force){
  const mj=room.mj;if(!mj||room.phase!=='mj')return;
  if(!force&&Date.now()<mj.nextAt)return;
  if(mj.phase==='claim')return; // 等人类决定
  if(mj.phase!=='discard')return;
  const seat=mj.turn,p=room.players[seat];
  if(!p||(!p.isBot&&!p.auto))return;
  const hand=mj.hands[seat],melds=mj.melds[seat].length;
  if(mj.justPeng!==seat&&canHu(hand,melds)){doHu(room,seat);return;} // 碰完的电脑也必须先打一张
  const gangs=gangOptions(mj,seat);
  if(gangs.length){doGangSelf(room,seat,gangs[0].tile,gangs[0].kind);return;}
  doDiscard(room,seat,botDiscard(hand,melds));
}
function viewMj(room,playerId,specOpts){
  const mj=room.mj;if(!mj)return null;
  const me=room.players.find(p=>p.id===playerId);
  const isSpec=!!specOpts; // 观战：只看所选一家手牌，没选定谁的都看不到，也没有任何动作
  const mySeat=isSpec?(specOpts.watchSeat!=null?specOpts.watchSeat:0):(me?me.seat:-1);
  let myActions=null;
  if(!isSpec&&room.phase==='mj'&&mySeat>=0){
    if(mj.phase==='discard'&&mj.turn===mySeat)
      myActions={discard:true,hu:mj.justPeng!==mySeat&&canHu(mj.hands[mySeat],mj.melds[mySeat].length),
        gangs:gangOptions(mj,mySeat)};
    else if(mj.phase==='claim'&&mj.pending&&mj.pending.waiting===mySeat){
      const p=mj.pending;
      myActions=p.type==='qiang'?{qiangHu:true,pass:true,tile:p.tile}
        :{peng:true,gang:!!(p.eligible.find(e=>e.seat===mySeat)||{}).gang,pass:true,tile:p.tile};
    }
  }
  return {dealer:mj.dealer,turn:mj.turn,phase:mj.phase,wallLeft:Math.max(0,mj.wall.length-reserveN(room)),birdsTotal:birdN(room),
    hands:mj.hands.map((h,i)=>(i===mySeat&&(!isSpec||specOpts.watchSeat!=null))?h.slice():null),
    handCounts:mj.hands.map(h=>h.length),
    melds:mj.melds,discards:mj.discards,lastDiscard:mj.lastDiscard,
    gangDelta:mj.gangDelta,birds:mj.birds,drawn:((!isSpec||specOpts.watchSeat!=null)&&mySeat===mj.turn)?mj.drawn:null,
    pending:mj.pending?{type:mj.pending.type,tile:mj.pending.tile,from:mj.pending.from,waiting:mj.pending.waiting}:null,
    event:mj.event,myActions};
}
module.exports={HZ,tileName,canHu,huWith,botDiscard,start,act,tick,viewMj,gangOptions,isBird};
