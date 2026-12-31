'use strict';
// 新化炸弹引擎：牌型判定 / AI / 计分。rank: 5..14(A),15(2),16(王赖子)
const RANKS=[5,6,7,8,9,10,11,12,13,14,15];
const SUITS=['♠','♥','♣','♦'];
let cardSeq=1;
function buildDeck(decks,jokers=true){
  const cards=[];
  for(let d=0;d<decks;d++) for(const r of RANKS) for(const s of SUITS)
    cards.push({id:cardSeq++,rank:r,suit:s});
  if(decks===4&&jokers) for(let i=0;i<8;i++) cards.push({id:cardSeq++,rank:16,suit:'王',joker:i<4?'big':'small'}); // 八张王赖子：4大王4小王，规则同为赖子
  if(decks===6&&jokers) for(let i=0;i<12;i++) cards.push({id:cardSeq++,rank:16,suit:'王',joker:i<6?'big':'small'}); // 6副十二张王赖子：6大王6小王
  return cards;
}
function shuffle(a){for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;}
function sortHand(h){h.sort((a,b)=>b.rank-a.rank||((b.joker==='big')-(a.joker==='big'))||a.suit.localeCompare(b.suit));return h;}
function countsOf(cards){const m=new Map();let j=0;for(const c of cards){if(c.rank===16)j++;else m.set(c.rank,(m.get(c.rank)||0)+1);}return{m,j};}
// 牌型判定，返回 {type,rank,len,count} 或 null。type: single pair triple straight pairchain plane bomb
function classify(cards,opts={}){
  const n=cards.length; if(!n)return null;
  const {m,j}=countsOf(cards);
  const ranks=[...m.keys()].sort((a,b)=>a-b);
  // 炸弹：同点数+王，4张起；全王4张起
  if(ranks.length<=1 && n>=4) return {type:'bomb',rank:ranks[0]||16,len:n,count:n};
  // 飞机：L连三条，带0..2L张，炸弹可拆（四张取三、余一作带牌）；6副禁飞机
  for(let L=opts.decks===6?0:Math.floor(n/3);L>=2;L--){
    const att=n-3*L; if(att>2*L) continue;
    for(let s=5;s+L-1<=15;s++){
      let deficit=0,ok=true;
      for(let r=s;r<s+L;r++){const c=m.get(r)||0; if(c===0&&j===0){ok=false;break;} deficit+=Math.max(0,3-c);}
      if(ok&&deficit<=j) return {type:'plane',rank:s+L-1,len:L,count:n};
    }
  }
  // 顺子 5-A，5张以上（单顺关则禁用）
  if(opts.straight!==false&&n>=5&&j<=n){
    for(let s=5;s+n-1<=14;s++){
      let deficit=0,ok=true;
      for(const [r,c] of m){if(r<s||r>=s+n||c>1){ok=false;break;}}
      if(!ok)continue;
      for(let r=s;r<s+n;r++) if(!m.has(r))deficit++;
      if(deficit<=j) return {type:'straight',rank:s+n-1,len:n,count:n};
    }
  }
  // 连对 2对以上，可到2（AA22算连对）
  if(n>=4&&n%2===0){
    const L=n/2;
    for(let s=5;s+L-1<=15;s++){
      let deficit=0,ok=true;
      for(const [r,c] of m){if(r<s||r>=s+L||c>2){ok=false;break;}}
      if(!ok)continue;
      for(let r=s;r<s+L;r++) deficit+=2-(m.get(r)||0);
      if(deficit<=j) return {type:'pairchain',rank:s+L-1,len:L,count:n};
    }
  }
  // 三张可带0/1/2单或一对（总3-5张），只看三张大小；6副三带不带牌，只出裸三张
  if(opts.decks===6?n===3:(n>=3&&n<=5)){
    for(const r of ranks){ if((m.get(r)||0)+j>=3 && (m.get(r)||0)>=1) return {type:'triple',rank:r,len:n,count:n}; }
    if(j>=3&&ranks.length===0) return {type:'triple',rank:16,len:n,count:n};
  }
  if(n===2&&(ranks.length===1||j>=1)) return {type:'pair',rank:ranks[0]||16,len:2,count:2};
  if(n===1) return {type:'single',rank:cards[0].rank,len:1,count:1};
  return null;
}
// 同点4/5张的候选牌型：本身是炸弹；只有从手里更大的同点炸弹拆出时，
// 才可改判三带一（4张）/三带一对（5张）。整组4/5张同点一律优先炸弹，
// 跟三带时也不能降级成三带。classify默认取炸弹，拆出场景由choosePlayType改判。
function classifyVariants(cards,opts={}){
  const primary=classify(cards,opts); if(!primary)return [];
  const out=[primary],n=cards.length;
  if(opts.decks!==6&&(n===4||n===5)&&cards.every(c=>c.rank===cards[0].rank)) // 6副无三带带牌，整组4/5只判炸弹
    out.push({type:'triple',rank:cards[0].rank,len:n,count:n,splitTriple:true});
  return out;
}
// 拆了哪些炸弹组（手里>=4张同点、只选一部分）；王赖子组不算拆炸，
// 王本来就是赖子，单张配牌不因手里有4王被禁。
function splitBombRanks(hand,cards){
  const sel=new Set(cards.map(c=>c.id)),out=[];
  for(const [r,cs] of groupByRank(hand)){
    if(r===16)continue;
    if(cs.length>=4){const k=cs.filter(c=>sel.has(c.id)).length;
      if(k>0&&k<cs.length)out.push(r);}
  }
  return out;
}
// 拆炸规则：所有炸弹都能随心拆，单张/对子/顺子/连对/三带/飞机/小炸弹
// 都可从炸弹里拆出，不限最后一手，无任何拆炸限制。
function splitAllowed(hand,cards,type,opts={}){
  return true;
}
// 按局面选牌型：整组4/5张同点默认按炸弹出（跟三带也不能自动降级三带）；
// 只有从更大炸弹拆出的4/5张才自动按三张出（不算炸弹、不算喜）。
// 玩家点「拆炸」按钮明确选三带时 opts.splitType='triple'，整组4/5张也按三带判（不算喜）；
// 不点拆炸不传splitType，永远整组炸弹。
function choosePlayType(hand,cards,target,opts={}){
  const variants=classifyVariants(cards,opts); if(!variants.length)return null;
  const triple=variants.find(v=>v.type==='triple'&&v.splitTriple);
  if(opts.splitType==='triple'&&triple)return triple;
  const splitTriple=triple&&splitBombRanks(hand,cards).length?triple:null;
  if(target){
    if(splitTriple&&target.type==='triple'&&beats(splitTriple,target))return splitTriple;
    const ok=variants.filter(v=>(v!==triple||splitTriple)&&beats(v,target)&&splitAllowed(hand,cards,v,opts));
    return ok.find(v=>v.type!=='bomb')||ok[0]||variants[0];
  }
  if(splitTriple)return splitTriple;
  return variants[0];
}
function beats(a,b){ // a能否管b
  if(!b)return true;
  if(a.type==='bomb'&&b.type!=='bomb')return true;
  if(a.type!=='bomb'&&b.type==='bomb')return false;
  if(a.type==='bomb')return a.count>b.count||(a.count===b.count&&a.rank>b.rank);
  if(a.type!==b.type)return false;
  if((a.type==='straight'||a.type==='pairchain'||a.type==='plane')&&a.len!==b.len)return false;
  return a.rank>b.rank;
}
// 喜分：取消特殊喜。门槛按副牌数；5/2/王线性多一张一喜，普通乘法翻倍不封顶、加法多一张多一喜
function xiThreshold(decks,rank,opts={}){
  if(rank===16)return decks===4?4:decks===6?5:Infinity; // 王喜：4副4起、6副5起
  if(rank===5||rank===15){
    let t=decks===2?4:decks===3?5:decks===6?9:7; // 6副9个5/9个2起喜
    // 开关关：5/2不再提前算喜，按普通牌阈值（2副5起/3副6起/4副8起/6副10起）
    if(rank===5&&opts.four5===false)t=decks===2?5:decks===3?6:decks===6?10:8;
    if(rank===15&&opts.four2===false)t=decks===2?5:decks===3?6:decks===6?10:8;
    return t;
  }
  return decks===2?5:decks===3?6:decks===6?10:8; // 6副普通牌10个起喜
}
function xiPoints(decks,rank,count,mode,opts={}){
  const t=xiThreshold(decks,rank,opts); if(count<t)return 0;
  if(rank===5||rank===15||rank===16)return count-t+1;
  return mode==='add'?count-t+1:Math.pow(2,count-t);
}
// 王喜：抓到就算——发牌时按抓到的王张数算（4张起1喜，多一张+1，线性不分加乘），
// 之后分开打/配赖子/剩余都保留，不因打出方式增减。
function dealtJokerXi(decks,jokerCount,opts={}){
  if(decks===6&&jokerCount===0&&opts.jokers!==false)return 1; // 6副无王喜：抓牌一张王都没有也算1喜（关王赖子不算）
  return xiPoints(decks,16,jokerCount,'add',opts);
}
// 炸弹喜分：匹赖子的不算喜——只按真实同点张数算，王赖子补的张数不计入喜。
// 例4副7个K+1王凑8张炸弹不算喜，8个K才算1喜，8个K+1王仍只算1喜。
// 纯王炸不再另算王喜：王喜已在发牌抓到时算过（dealtJokerXi），打出/剩余都不重复算。
// 返回 {rank,count(真实张数),total(炸弹总张数),jokers(赖子张数),pts}，非炸弹返回null。
function bombXi(decks,cards,mode,opts={}){
  const t=classify(cards,opts); if(!t||t.type!=='bomb')return null;
  const {m,j}=countsOf(cards);
  const count=t.rank===16?j:(m.get(t.rank)||0);
  const pts=t.rank===16?0:xiPoints(decks,t.rank,count,mode,opts);
  return {rank:t.rank,count,total:t.count,jokers:j,pts};
}
function pointValue(rank){return rank===5?5:(rank===10||rank===13)?10:0;}
// ---- AI 候选生成 ----
function groupByRank(hand){const g=new Map();for(const c of hand){if(!g.has(c.rank))g.set(c.rank,[]);g.get(c.rank).push(c);}return g;}
function candidates(hand,opts={}){
  const six=opts.decks===6; // 6副禁飞机、三带不带牌：AI/提示候选不生成这两类
  const g=groupByRank(hand),out=[],jokers=g.get(16)||[];
  const take=(rank,k)=> (g.get(rank)||[]).slice(0,k);
  for(const r of RANKS){
    const cs=g.get(r)||[]; if(!cs.length)continue;
    out.push(cs.slice(0,1));
    if(cs.length>=2)out.push(cs.slice(0,2));
    if(cs.length>=3){out.push(cs.slice(0,3));
      if(!six){const rest=hand.filter(c=>c.rank!==r&&c.rank!==16).sort((a,b)=>a.rank-b.rank);
      // 带牌优先用散单（不成对的点数），不拆对子/炸弹
      const loose=rest.filter(c=>(g.get(c.rank)||[]).length===1);
      const attPool=[...loose,...rest.filter(c=>!loose.includes(c))];
      if(attPool.length>=1)out.push([...cs.slice(0,3),attPool[0]]);
      if(attPool.length>=2)out.push([...cs.slice(0,3),...attPool.slice(0,2)]);
      const smallPair=RANKS.find(x=>x!==r&&(g.get(x)||[]).length===2);
      if(smallPair)out.push([...cs.slice(0,3),...g.get(smallPair)]);
      const bombPair=RANKS.find(x=>x!==r&&(g.get(x)||[]).length>=4);
      if(bombPair)out.push([...cs.slice(0,3),...(g.get(bombPair)||[]).slice(0,2)]);} // 拆炸作对子带牌
    }
    if(cs.length>=4){out.push(cs.slice()); // 炸弹整组（整组4/5张只按炸弹，不生成三带版）
      if(!six&&cs.length>=5)out.push(cs.slice(0,4)); // 拆出三带一（4张同点，6副禁）
      if(!six&&cs.length>=6)out.push(cs.slice(0,5)); // 从大炸拆出三带一对（5张同点，6副禁）
      out.push(cs.slice(0,2));} // 拆炸出对（随心拆，评分会重罚避免浪费）
    if(cs.length>=3&&jokers.length&&cs.length<8)out.push([...cs,...jokers.slice(0,Math.min(jokers.length,4))]);
  }
  if(jokers.length>=4)out.push(jokers.slice());
  if(jokers.length>=1)out.push(jokers.slice(0,1));
  // 顺子/连对/飞机（不用王的简单版，足够AI与提示）
  for(let s=5;s<=10;s++){const seq=[];for(let r=s;r<=14;r++){if((g.get(r)||[]).length>=1)seq.push(g.get(r)[0]);else break;if(seq.length>=5)out.push(seq.slice());}}
  for(let s=5;s<=14;s++){const seq=[];for(let r=s;r<=15;r++){if((g.get(r)||[]).length>=2)seq.push(...g.get(r).slice(0,2));else break;if(seq.length>=4)out.push(seq.slice());}}
  for(let s=5;!six&&s<=14;s++){const core=[];let L=0;for(let r=s;r<=15;r++){if((g.get(r)||[]).length>=3){core.push(...g.get(r).slice(0,3));L++;}else break;
    if(L>=2){out.push(core.slice());
      const used=new Set(core.map(c=>c.id));
      const rest=hand.filter(c=>!used.has(c.id)&&c.rank!==16).sort((a,b)=>a.rank-b.rank);
      // 带牌优先散单和拆炸余牌，其次小牌；给满带/半带两种
      const loose=rest.filter(c=>(g.get(c.rank)||[]).length===1||(g.get(c.rank)||[]).length>=4);
      const attPool=[...loose,...rest.filter(c=>!loose.includes(c))];
      const att=Math.min(attPool.length,2*L);
      if(att>0)out.push([...core,...attPool.slice(0,att)]);
      if(att>2)out.push([...core,...attPool.slice(0,Math.ceil(att/2))]);
    }}}
  // 去重并判定
  const seen=new Set(),res=[];
  for(const cs of out){const base=cs.map(c=>c.id).sort((a,b)=>a-b).join(',');
    for(const t of classifyVariants(cs,opts)){if(t.splitTriple&&!splitBombRanks(hand,cs).length)continue; // 整组炸弹不降级三带，拆出的才有三带版
      const key=base+'|'+t.type;if(seen.has(key))continue;seen.add(key);
      res.push({cards:cs,...t});}}
  return res;
}
// 选中牌是否拆了手里的炸弹（某点数手里>=4张，只选了其中一部分）
function splitsBomb(hand,cards){
  const sel=new Set(cards.map(c=>c.id));
  for(const [r,cs] of groupByRank(hand)){
    if(cs.length>=4){const k=cs.filter(c=>sel.has(c.id)).length;
      if(k>0&&k<cs.length)return r;}
  }
  return 0;
}
// 估算剩余手牌大概还要几手出完（越少越好），快速启发式不递归生成候选
function estimateMoves(hand,opts={}){
  const g=groupByRank(hand);let moves=0;
  const cnt=r=>(g.get(r)||[]).length;
  // 长顺子/连对/飞机各算一手并扣掉对应牌
  const used=new Map();const take=(r,k)=>used.set(r,(used.get(r)||0)+k);
  const left=r=>cnt(r)-(used.get(r)||0);
  for(let start=5;start<=10;start++){let len=0;for(let r=start;r<=14;r++){if(left(r)>=1)len++;else break;}
    if(opts.straight!==false&&len>=5){moves++;for(let r=start;r<start+len;r++)take(r,1);}}
  for(let start=5;start<=14;start++){let len=0;for(let r=start;r<=15;r++){if(left(r)>=2)len++;else break;}
    if(len>=2){moves++;for(let r=start;r<start+len;r++)take(r,2);}}
  for(let start=5;opts.decks!==6&&start<=14;start++){let len=0;for(let r=start;r<=15;r++){if(left(r)>=3)len++;else break;}
    if(len>=2){moves++;for(let r=start;r<start+len;r++)take(r,3);}} // 6副无飞机，估手数不按飞机算
  for(const r of [...RANKS,16]){const k=left(r);if(k<=0)continue;
    if(k>=4)moves+=1;            // 炸弹一手
    else if(k===3)moves+=1;      // 三张可带牌
    else moves+=1;               // 对子/单张
  }
  return moves;
}
// 出这手牌的代价：拆结构/拆炸/浪费大牌罚分，走掉长牌型/减少手数奖励
function playCost(hand,cand,ctx={}){
  const ids=new Set(cand.cards.map(c=>c.id));
  const remain=hand.filter(c=>!ids.has(c.id));
  let cost=estimateMoves(remain,ctx)*14;
  cost+=cand.rank*0.6;                       // 用越大的牌越贵
  if(cand.type==='bomb')cost+=60+cand.count*6; // 炸弹很贵
  if(splitsBomb(hand,cand.cards))cost+=45;   // 拆炸重罚
  if(cand.splitTriple)cost+=50;              // 拆大炸当三带出代价高，AI不主动这样出
  const g=groupByRank(hand),used=new Map();
  for(const c of cand.cards)used.set(c.rank,(used.get(c.rank)||0)+1);
  for(const [r,k] of used){const total=(g.get(r)||[]).length;
    if(total>=3&&k<total&&cand.type!=='plane')cost+=10; // 拆三张/对子结构
    if(total===2&&k===1)cost+=6;}
  cost-=cand.count*2.2;                      // 一次走掉越多越好
  if(['plane','straight','pairchain'].includes(cand.type))cost-=8;
  // 领出时别白送分牌单张（5/10/K）
  if(!ctx.target&&cand.count===1)cost+=pointValue(cand.rank)*0.8;
  return cost;
}
// 包庄评估：炸弹/2/王/长牌型加分，散小单扣分
function baoScore(hand,opts={}){
  const g=groupByRank(hand);let s=0;
  for(const [r,cs] of g){
    if(cs.length>=4)s+=6+(cs.length-4)*3;
    if(r===15)s+=cs.length*1.2;
    if(r===16)s+=cs.length*2;
    if(cs.length===1&&r<=9)s-=1.2;
    if(cs.length===3)s+=1;
  }
  const long=candidates(hand,opts).filter(c=>['plane','straight','pairchain'].includes(c.type));
  if(long.length)s+=Math.min(6,Math.max(...long.map(c=>c.count))*0.4);
  s-=estimateMoves(hand,opts)*0.7;
  return s;
}
function shouldBao(hand,decks,opts={}){
  if(decks>=4)return false; // 4副/6副不能包庄，电脑永不触发包庄
  const th=decks===2?16:decks===3?40:66; // 约前10%牌力才包庄
  return baoScore(hand,opts)>=th;
}
// AI选牌：target为要管的牌型或null(领出)
// ctx {teammateWinning, trickPoints, oppMinCards, mateCards, nextOppCards, straight}
function aiChoose(hand,target,ctx={}){
  let cands=candidates(hand,ctx);
  // 拆炸无限制：AI候选含拆炸单张/对子/顺子/连对/三带/飞机，评分仍罚拆炸避免浪费
  if(!cands.length)return hand.length?[hand.slice().sort((a,b)=>a.rank-b.rank)[0]]:null;
  // 硬规则：队友是当前最大出牌人时绝不炸、不压——哪怕自己一手能走完也不要
  // （旧版走完例外排在这条之前，残局只剩炸弹/一手牌时电脑会炸队友）
  if(target&&ctx.teammateWinning)return null;
  const finish=cands.filter(c=>c.count===hand.length)
    .sort((a,b)=>(a.type==='bomb')-(b.type==='bomb'));
  if(finish.length&&(!target||beats(finish[0],target)))return finish[0].cards;
  const byCost=arr=>arr.slice().sort((a,b)=>playCost(hand,a,{...ctx,target})-playCost(hand,b,{...ctx,target}));
  if(!target){
    // 队友报单：送最小单张让他走
    if(ctx.mateCards===1){
      const singles=cands.filter(c=>c.type==='single'&&c.rank<15).sort((a,b)=>a.rank-b.rank);
      if(singles.length)return singles[0].cards;
    }
    let pool=cands.filter(c=>c.type!=='bomb');
    if(!pool.length)pool=cands;
    // 下家对手报单：不领小单张，领对子/长牌型/大单
    if(ctx.nextOppCards===1){
      const safe=pool.filter(c=>c.type!=='single'||c.rank>=14);
      if(safe.length)pool=safe;
    }
    // 残局两手能走完：先出小的一手留大牌收尾
    return byCost(pool)[0].cards;
  }
  if(ctx.teammateWinning)return null; // 队友大着不压（上方硬规则已处理，这里双保险）
  const beat=cands.filter(c=>beats(c,target));
  if(!beat.length)return null;
  const nonBomb=beat.filter(c=>c.type!=='bomb');
  if(nonBomb.length){
    // 对手报单且这手是单张：必须管住，用最小能管的
    return byCost(nonBomb)[0].cards;
  }
  // 只有炸弹：抢分/保分/拦报单/残局才炸，用最小够用的炸
  const pts=ctx.trickPoints||0;
  const mustBomb=pts>=15||ctx.oppMinCards<=2||hand.length<=8||target.type==='bomb'&&pts>=10;
  if(mustBomb)return beat.slice().sort((a,b)=>a.count-b.count||a.rank-b.rank)[0].cards;
  return null;
}
module.exports={RANKS,SUITS,buildDeck,shuffle,sortHand,classify,classifyVariants,choosePlayType,splitAllowed,splitBombRanks,beats,xiThreshold,xiPoints,dealtJokerXi,bombXi,pointValue,candidates,aiChoose,groupByRank,splitsBomb,estimateMoves,baoScore,shouldBao};
