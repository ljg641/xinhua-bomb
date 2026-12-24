const CACHE='xhb-v52-portraitfill';
// 流畅缓存策略:
// - 首页:网络优先但900ms没回来就先用缓存打开(弱网/服务器唤醒不白屏),后台更新缓存;有网时仍是最新版
// - 语音:网络优先(换语音包立刻生效),断网才用缓存;牌图/图标:缓存优先+后台更新
// - 接口:/api/不缓存
self.addEventListener('install',e=>{e.waitUntil(caches.open(CACHE).then(c=>c.addAll(['/','/manifest.json','/icon.svg','/icon-192.png','/icon-512.png','/apple-touch-icon.png','/char-f.webp','/char-m.webp'])));self.skipWaiting();});
self.addEventListener('activate',e=>{e.waitUntil(caches.keys().then(ks=>Promise.all(ks.filter(k=>k!==CACHE).map(k=>caches.delete(k)))).then(()=>self.clients.claim()));});
self.addEventListener('fetch',e=>{
  const url=new URL(e.request.url);
  if(e.request.method!=='GET'||url.pathname.startsWith('/api/')||url.pathname.endsWith('.mp3')||url.pathname.endsWith('.mp4'))return; // 背景音走HTTP缓存,SW不拦Range
  const isHome=url.pathname==='/'||url.pathname==='/index.html';
  e.respondWith(caches.open(CACHE).then(async cache=>{
    const cached=await cache.match(e.request);
    const net=fetch(e.request).then(r=>{if(r&&r.ok)cache.put(e.request,r.clone());return r;});
    if(isHome){
      if(!cached)return net;
      return Promise.race([net,new Promise(res=>setTimeout(()=>res(cached),900))]).catch(()=>cached);
    }
    if(url.pathname==='/voice.js')return net.catch(()=>cached); // 语音包网络优先,防旧缓存盖新版
    if(cached){net.catch(()=>{});return cached;}
    return net;
  }));
});
