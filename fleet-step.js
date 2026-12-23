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
 .fleet-step-overlay{position:fixed!important;z-index:2147483500!important;inset:0!important;width:100vw!important;height:100dvh!important;max-width:none!important;max-height:none!important;margin:0!important;padding:0!important;border:0!important;background:transparent!important;overflow:hidden;pointer-events:none!important;visibility:visible!important;box-sizing:border-box!important;isolation:isolate}
 .fleet-step-overlay::backdrop{background:transparent!important;pointer-events:none}
 .fleet-step-overlay::before,.fleet-step-overlay::after{content:"";position:absolute;left:0;right:0;height:50.25%;background:#050505;will-change:transform}
 .fleet-step-overlay::before{top:0;box-shadow:0 8px 22px #0002}
 .fleet-step-overlay::after{bottom:0;box-shadow:0 -8px 22px #0002}
 .fleet-step-overlay .aperture-texture{position:absolute;top:50%;left:0;right:0;pointer-events:none;white-space:nowrap;overflow:hidden;font:500 7px/8px ui-monospace,SFMono-Regular,monospace;letter-spacing:.42em;color:#aeb7b8;opacity:0;height:8px;text-align:center;mask-image:linear-gradient(90deg,transparent,#000 15%,#000 85%,transparent)}
 .fleet-step-overlay[data-phase="out"] .aperture-texture{animation:aperture-text-close 270ms cubic-bezier(.55,.05,.3,1) both}
 .fleet-step-overlay[data-phase="in"] .aperture-texture{animation:aperture-text-open 310ms cubic-bezier(.16,.72,.24,1) both}
 @keyframes aperture-text-close{0%{transform:translateY(-50vh);opacity:0}18%{opacity:.3}76%{opacity:.2}100%{transform:translateY(0);opacity:0}}
 @keyframes aperture-text-open{0%{transform:translateY(0);opacity:0}22%{opacity:.23}76%{opacity:.14}100%{transform:translateY(-50vh);opacity:0}}
 .fleet-step-overlay[data-phase="out"]{animation:fleet-step-out 270ms linear both}
 .fleet-step-overlay[data-phase="out"]::before{animation:aperture-top-close 270ms cubic-bezier(.55,.05,.3,1) both}
 .fleet-step-overlay[data-phase="out"]::after{animation:aperture-bottom-close 270ms cubic-bezier(.55,.05,.3,1) both}
 .fleet-step-overlay[data-phase="in"]{animation:fleet-step-in 310ms linear both}
 .fleet-step-overlay[data-phase="in"]::before{animation:aperture-top-open 310ms cubic-bezier(.16,.72,.24,1) both}
 .fleet-step-overlay[data-phase="in"]::after{animation:aperture-bottom-open 310ms cubic-bezier(.16,.72,.24,1) both}
 @keyframes fleet-step-out{from{opacity:1}to{opacity:1}}@keyframes fleet-step-in{from{opacity:1}to{opacity:1}}
 @keyframes aperture-top-close{from{transform:translateY(-105%)}to{transform:translateY(0)}}
 @keyframes aperture-bottom-close{from{transform:translateY(105%)}to{transform:translateY(0)}}
 @keyframes aperture-top-open{from{transform:translateY(0)}to{transform:translateY(-105%)}}
 @keyframes aperture-bottom-open{from{transform:translateY(0)}to{transform:translateY(105%)}}
 @media(prefers-reduced-motion:reduce),(forced-colors:active){.fleet-step-overlay{display:none!important}html[data-fleet-step="incoming"] body{visibility:visible!important}}`;
 document.head.append(style);
 if(arrival){root.dataset.fleetStep='incoming';setTimeout(()=>{if(root.dataset.fleetStep==='incoming')delete root.dataset.fleetStep},2200)}
 function clearURL(){const u=new URL(location.href);if(u.searchParams.has('fleetstep')){u.searchParams.delete('fleetstep');history.replaceState(history.state,'',u.href)}}
 function remove(){overlay?.remove();overlay=null;delete root.dataset.fleetStep;document.querySelector('#fleet-step-no-native')?.remove();running=false;clearTimeout(timer)}
 function noNative(){if(document.querySelector('#fleet-step-no-native'))return;let s=document.createElement('style');s.id='fleet-step-no-native';s.textContent='@view-transition{navigation:none}';document.head.append(s)}
 function make(phase){
  const o=document.createElement('div');o.className='fleet-step-overlay';o.setAttribute('aria-hidden','true');o.dataset.phase=phase;
  const e=document.createElement('span');e.className='aperture-texture';e.textContent=('01:0/1.0+10:1.01/0 ').repeat(40);o.append(e);
  if(typeof o.showPopover==='function')o.setAttribute('popover','manual');
  document.body.append(o);try{o.showPopover?.()}catch{document.querySelector('dialog[open].company-menu-dialog')?.close()}
  return o
 }
 function incoming(){
  if(!arrival||motion.matches){remove();clearURL();return}
  noNative();overlay=make('in');root.dataset.fleetStep='playing';
  overlay.addEventListener('animationend',e=>{if(e.target===overlay&&e.animationName==='fleet-step-in'){remove();clearURL()}},{once:false});
  timer=setTimeout(()=>{remove();clearURL()},690)
 }
 document.addEventListener('DOMContentLoaded',incoming,{once:true});
 document.addEventListener('click',event=>{
  const a=event.target.closest?.('a[href]');if(!a||running||motion.matches||event.defaultPrevented||event.button!==0||event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||a.target||a.download||a.hasAttribute('data-no-fleet-step')||(a.matches('.lab-wheel-item')&&a.getAttribute('aria-current')!=='true'))return;
  let u;try{u=cleaned(new URL(a.href))}catch{return}const here=cleaned(new URL(location.href)); if(!isPage(u)||u.pathname===here.pathname&&u.search===here.search)return;
  // Never trap a click if storage is unavailable; normal browser navigation is always valid.
  try{sessionStorage.setItem(key,JSON.stringify({to:u.pathname+u.search,at:Date.now()}))}catch{return}
  event.preventDefault();event.stopImmediatePropagation();running=true;noNative();root.dataset.fleetStep='leaving';overlay=make('out');
  // Preserve query/hash and deliberately fetch the same deployed transition version on the other side.
  const dest=new URL(u.href);dest.searchParams.set('fleetstep','3');let moved=false;
  function navigate(){if(moved)return;moved=true;overlay.style.opacity='1';location.assign(dest.href)}
  overlay.addEventListener('animationend',e=>{if(e.target===overlay&&e.animationName==='fleet-step-out')navigate()});
  timer=setTimeout(navigate,500)
 },true);
 addEventListener('pageshow',e=>{if(e.persisted){remove();clearURL()}});
 addEventListener('pageswap',e=>{if(root.hasAttribute('data-fleet-step'))e.viewTransition?.skipTransition()});
 addEventListener('pagereveal',e=>{if(root.hasAttribute('data-fleet-step'))e.viewTransition?.skipTransition()});
})();