self.addEventListener('install',e=>{e.waitUntil(caches.open('xhb-v1').then(c=>c.addAll(['/','/manifest.json','/icon.svg'])));self.skipWaiting();});
self.addEventListener('fetch',e=>{if(e.request.url.includes('/api/'))return;e.respondWith(fetch(e.request).catch(()=>caches.match(e.request)));});
