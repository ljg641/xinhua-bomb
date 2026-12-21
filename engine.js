'use strict';
// 新化炸弹引擎：牌型判定 / AI / 计分。rank: 5..14(A),15(2),16(王赖子)
const RANKS=[5,6,7,8,9,10,11,12,13,14,15];
const SUITS=['♠','♥','♣','♦'];
let cardSeq=1;
function buildDeck(decks,jokers=true){
  const cards=[];
  for(let d=0;d<decks;d++) for(const r of RANKS) for(const s of SUITS)
    cards.push({id:cardSeq++,rank:r,suit:s});
  if(decks===4&&jokers) for(let i=0;i<8;i++) cards.push({id:cardSeq++,rank:16,suit:'王'});
  return cards;
}
function shuffle(a){for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;}
function sortHand(h){h.sort((a,b)=>b.rank-a.rank||a.suit.localeCompare(b.suit));return h;}
function countsOf(cards){const m=new Map();let j=0;for(const c of cards){if(c.rank===16)j++;else m.set(c.rank,(m.get(c.rank)||0)+1);}return{m,j};}
// 牌型判定，返回 {type,rank,len,count} 或 null。type: single pair triple straight pairchain plane bomb
function classify(cards,opts={}){
  const n=cards.length; if(!n)return null;
  const {m,j}=countsOf(cards);
  const ranks=[...m.keys()].sort((a,b)=>a-b);
  // 炸弹：同点数+王，4张起；全王4张起
  if(ranks.length<=1 && n>=4) return {type:'bomb',rank:ranks[0]||16,len:n,count:n};
  // 飞机：L连三条，带0..2L张，炸弹可拆（四张取三、余一作带牌）
  for(let L=Math.floor(n/3);L>=2;L--){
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
  // 三张可带0/1/2单或一对（总3-5张），只看三张大小
  if(n>=3&&n<=5){
    for(const r of ranks){ if((m.get(r)||0)+j>=3 && (m.get(r)||0)>=1) return {type:'triple',rank:r,len:n,count:n}; }
    if(j>=3&&ranks.length===0) return {type:'triple',rank:16,len:n,count:n};
  }
  if(n===2&&(ranks.length===1||j>=1)) return {type:'pair',rank:ranks[0]||16,len:2,count:2};
  if(n===1) return {type:'single',rank:cards[0].rank,len:1,count:1};
  return null;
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
  if(rank===16)return decks===4?4:Infinity;
  if(rank===5||rank===15){
    let t=decks===2?4:decks===3?5:7;
    if(decks===2&&rank===5&&opts.four5===false)t=5;
    if(decks===2&&rank===15&&opts.four2===false)t=5;
    return t;
  }
  return decks===2?5:decks===3?6:8;
}
function xiPoints(decks,rank,count,mode,opts={}){
  const t=xiThreshold(decks,rank,opts); if(count<t)return 0;
  if(rank===5||rank===15||rank===16)return count-t+1;
  return mode==='add'?count-t+1:Math.pow(2,count-t);
}
function pointValue(rank){return rank===5?5:(rank===10||rank===13)?10:0;}
// ---- AI 候选生成 ----
function groupByRank(hand){const g=new Map();for(const c of hand){if(!g.has(c.rank))g.set(c.rank,[]);g.get(c.rank).push(c);}return g;}
function candidates(hand,opts={}){
  const g=groupByRank(hand),out=[],jokers=g.get(16)||[];
  const take=(rank,k)=> (g.get(rank)||[]).slice(0,k);
  for(const r of RANKS){
    const cs=g.get(r)||[]; if(!cs.length)continue;
    out.push(cs.slice(0,1));
    if(cs.length>=2)out.push(cs.slice(0,2));
    if(cs.length>=3){out.push(cs.slice(0,3));
      const rest=hand.filter(c=>c.rank!==r&&c.rank!==16).sort((a,b)=>a.rank-b.rank);
      if(rest.length>=2)out.push([...cs.slice(0,3),...rest.slice(0,2)]);
    }
    if(cs.length>=4)out.push(cs.slice()); // 炸弹整组
    if(cs.length>=3&&jokers.length&&cs.length<8)out.push([...cs,...jokers.slice(0,Math.min(jokers.length,4))]);
  }
  if(jokers.length>=4)out.push(jokers.slice());
  if(jokers.length>=1)out.push(jokers.slice(0,1));
  // 顺子/连对/飞机（不用王的简单版，足够AI与提示）
  for(let s=5;s<=10;s++){const seq=[];for(let r=s;r<=14;r++){if((g.get(r)||[]).length>=1)seq.push(g.get(r)[0]);else break;if(seq.length>=5)out.push(seq.slice());}}
  for(let s=5;s<=14;s++){const seq=[];for(let r=s;r<=15;r++){if((g.get(r)||[]).length>=2)seq.push(...g.get(r).slice(0,2));else break;if(seq.length>=4)out.push(seq.slice());}}
  for(let s=5;s<=14;s++){const core=[];let L=0;for(let r=s;r<=15;r++){if((g.get(r)||[]).length>=3){core.push(...g.get(r).slice(0,3));L++;}else break;
    if(L>=2){out.push(core.slice());
      const used=new Set(core.map(c=>c.id));
      const rest=hand.filter(c=>!used.has(c.id)&&c.rank!==16).sort((a,b)=>a.rank-b.rank);
      const att=Math.min(rest.length,2*L);
      if(att>0)out.push([...core,...rest.slice(0,att)]);
    }}}
  // 去重并判定
  const seen=new Set(),res=[];
  for(const cs of out){const key=cs.map(c=>c.id).sort((a,b)=>a-b).join(',');if(seen.has(key))continue;seen.add(key);
    const t=classify(cs,opts); if(t)res.push({cards:cs,...t});}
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
// AI选牌：target为要管的牌型或null(领出)；ctx {teammateWinning, trickPoints, handCount, straight, lastSplit}
function aiChoose(hand,target,ctx={}){
  let cands=candidates(hand,ctx);
  if(ctx.lastSplit===false)cands=cands.filter(c=>!splitsBomb(hand,c.cards)||c.count===hand.length);
  if(!cands.length)cands=candidates(hand,ctx).filter(c=>c.count===1);
  const finish=cands.filter(c=>c.count===hand.length);
  if(finish.length)return finish[0].cards;
  if(!target){
    const nonBomb=cands.filter(c=>c.type!=='bomb');
    // 领出优先走长牌型/小牌，保留炸弹
    nonBomb.sort((a,b)=>(b.count-a.count)||(a.rank-b.rank));
    const long=nonBomb.find(c=>c.count>=5);
    if(long)return long.cards;
    nonBomb.sort((a,b)=>a.rank-b.rank||b.count-a.count);
    return (nonBomb[0]||cands[0]).cards;
  }
  if(ctx.teammateWinning&&hand.length>2)return null; // 队友大着不压
  const beat=cands.filter(c=>beats(c,target));
  if(!beat.length)return null;
  const nonBomb=beat.filter(c=>c.type!=='bomb').sort((a,b)=>a.rank-b.rank||a.count-b.count);
  if(nonBomb.length)return nonBomb[0].cards;
  // 只有炸弹：桌面有分或对手快走完才炸
  if((ctx.trickPoints||0)>=10||ctx.oppMinCards<=2||hand.length<=6){
    return beat.sort((a,b)=>a.count-b.count||a.rank-b.rank)[0].cards;
  }
  return null;
}
module.exports={RANKS,SUITS,buildDeck,shuffle,sortHand,classify,beats,xiThreshold,xiPoints,pointValue,candidates,aiChoose,groupByRank,splitsBomb};
