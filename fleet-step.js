/* Plenum fleet page step: one short, restrained, same-origin navigation transition. */
(()=>{
 const root=document.documentElement, key='plenum-fleet-step-v1', motion=matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
 const isPage=u=>u.origin===location.origin&&/^\/(?:Plenum|Plum|Suprastition|EMBR)(?:\/|$)/i.test(u.pathname)&&(/\/$|\.html$/i.test(u.pathname));
 const cleaned=u=>{const x=new URL(u.href);x.searchParams.delete('fleetstep');return x};
 const current=cleaned(new URL(location.href));
 let arrival=false,running=false,overlay,timer;
 try{const m=JSON.parse(sessionStorage.getItem(key)||'null');arrival=!!m&&m.to===current.pathname+current.search&&Date.now()-m.at<10000; if(arrival)sessionStorage.removeItem(key)}catch{}
 if(motion.matches)arrival=false;
 const style=document.createElement('style');style.id='fleet-step-rules';
 style.textContent=`html[data-fleet-step="incoming"]{background:#050505!important;color-scheme:dark!important}html[data-fleet-step="incoming"] body{visibility:hidden!important}
 .fleet-step-overlay{position:fixed!important;z-index:2147483500!important;inset:0!important;width:100vw!important;height:100dvh!important;max-width:none!important;max-height:none!important;margin:0!important;padding:0!important;border:0!important;background:#050505!important;color:#a9a9a9;overflow:hidden;pointer-events:none!important;visibility:visible!important;box-sizing:border-box!important;isolation:isolate}
 .fleet-step-overlay::backdrop{background:transparent!important;pointer-events:none}
 .fleet-step-overlay i{display:block;position:absolute;left:var(--x);top:var(--y);width:var(--w);height:var(--h);background:linear-gradient(90deg,#202123,#777b7f 48%,#17191b);opacity:0;transform:translateX(0);filter:blur(.3px);animation:fleet-step-grain 260ms linear both;animation-delay:var(--d)}
 .fleet-step-overlay[data-phase="out"]{animation:fleet-step-out 250ms cubic-bezier(.2,.65,.35,1) both}
 .fleet-step-overlay[data-phase="in"]{animation:fleet-step-in 290ms cubic-bezier(.22,.75,.4,1) both}
 @keyframes fleet-step-out{0%{opacity:0}18%{opacity:.26}28%{opacity:.19}48%{opacity:.67}62%{opacity:.60}82%,100%{opacity:1}}
 @keyframes fleet-step-in{0%{opacity:1}20%{opacity:.85}35%{opacity:.65}43%{opacity:.7}63%{opacity:.24}82%,100%{opacity:0}}
 @keyframes fleet-step-grain{0%{opacity:0;transform:translateX(-8px)}19%{opacity:.42;transform:translateX(0)}35%{opacity:.13;transform:translateX(5px)}60%{opacity:.24;transform:translateX(-3px)}86%,100%{opacity:0;transform:translateX(3px)}}
 @media(prefers-reduced-motion:reduce),(forced-colors:active){.fleet-step-overlay{display:none!important}html[data-fleet-step="incoming"] body{visibility:visible!important}}`;
 document.head.append(style);
 if(arrival){root.dataset.fleetStep='incoming';setTimeout(()=>{if(root.dataset.fleetStep==='incoming')delete root.dataset.fleetStep},2200)}
 function clearURL(){const u=new URL(location.href);if(u.searchParams.has('fleetstep')){u.searchParams.delete('fleetstep');history.replaceState(history.state,'',u.href)}}
 function remove(){overlay?.remove();overlay=null;delete root.dataset.fleetStep;document.querySelector('#fleet-step-no-native')?.remove();running=false;clearTimeout(timer)}
 function noNative(){if(document.querySelector('#fleet-step-no-native'))return;let s=document.createElement('style');s.id='fleet-step-no-native';s.textContent='@view-transition{navigation:none}';document.head.append(s)}
 function make(phase){
  const o=document.createElement('div');o.className='fleet-step-overlay';o.setAttribute('aria-hidden','true');o.dataset.phase=phase;
  let seed=3417;const rand=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/4294967296);
  for(let i=0;i<24;i++){let b=document.createElement('i');b.style.setProperty('--x',Math.round(rand()*89)+'%');b.style.setProperty('--y',Math.round(rand()*96)+'%');b.style.setProperty('--w',(4+Math.round(rand()*28))+'%');b.style.setProperty('--h',(2+Math.round(rand()*10))+'px');b.style.setProperty('--d',Math.round(rand()*75)+'ms');o.append(b)}
  if(typeof o.showPopover==='function')o.setAttribute('popover','manual');
  document.body.append(o);try{o.showPopover?.()}catch{document.querySelector('dialog[open].company-menu-dialog')?.close()}
  return o
 }
 function incoming(){
  if(!arrival||motion.matches){remove();clearURL();return}
  noNative();overlay=make('in');root.dataset.fleetStep='playing';
  overlay.addEventListener('animationend',e=>{if(e.target===overlay&&e.animationName==='fleet-step-in'){remove();clearURL()}},{once:false});
  timer=setTimeout(()=>{remove();clearURL()},650)
 }
 document.addEventListener('DOMContentLoaded',incoming,{once:true});
 document.addEventListener('click',event=>{
  const a=event.target.closest?.('a[href]');if(!a||running||motion.matches||event.defaultPrevented||event.button!==0||event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||a.target||a.download||a.hasAttribute('data-no-fleet-step')||(a.matches('.lab-wheel-item')&&a.getAttribute('aria-current')!=='true'))return;
  let u;try{u=cleaned(new URL(a.href))}catch{return}const here=cleaned(new URL(location.href)); if(!isPage(u)||u.pathname===here.pathname&&u.search===here.search)return;
  // Never trap a click if storage is unavailable; normal browser navigation is always valid.
  try{sessionStorage.setItem(key,JSON.stringify({to:u.pathname+u.search,at:Date.now()}))}catch{return}
  event.preventDefault();event.stopImmediatePropagation();running=true;noNative();root.dataset.fleetStep='leaving';overlay=make('out');
  // Preserve query/hash and deliberately fetch the same deployed transition version on the other side.
  const dest=new URL(u.href);dest.searchParams.set('fleetstep','1');let moved=false;
  function navigate(){if(moved)return;moved=true;overlay.style.opacity='1';location.assign(dest.href)}
  overlay.addEventListener('animationend',e=>{if(e.target===overlay&&e.animationName==='fleet-step-out')navigate()});
  timer=setTimeout(navigate,480)
 },true);
 addEventListener('pageshow',e=>{if(e.persisted){remove();clearURL()}});
 addEventListener('pageswap',e=>{if(root.hasAttribute('data-fleet-step'))e.viewTransition?.skipTransition()});
 addEventListener('pagereveal',e=>{if(root.hasAttribute('data-fleet-step'))e.viewTransition?.skipTransition()});
})();