/* One direction, one continuous sweep. Cover the document swap, not a fake loading delay. */
(()=>{
 const root=document.documentElement,key='plenum-fleet-native-v4',quiet=matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
 const page=u=>u.origin===location.origin&&/^\/(?:Plenum|Plum|Suprastition|EMBR)(?:\/|$)/i.test(u.pathname)&&(/\/$|\.html$/i.test(u.pathname));
 const clean=u=>{const v=new URL(u.href);v.searchParams.delete('fleetstep');return v};
 const here=clean(new URL(location.href));let arrival=false,running=false,overlay=null,timer=0;
 try{const m=JSON.parse(sessionStorage.getItem(key)||'null');arrival=!!m&&m.to===here.pathname+here.search&&Date.now()-m.at<10000;if(arrival){sessionStorage.removeItem(key);if(!quiet.matches)root.dataset.fleetStep='incoming'}}catch{}
 const css=document.createElement('style');css.id='fleet-step-rules';
 css.textContent=`
 @view-transition{navigation:none}
 html[data-fleet-step="incoming"]{background:#050505!important;color-scheme:dark!important}
 html[data-fleet-step="incoming"] body{visibility:hidden!important}
 .fleet-step-overlay{position:fixed!important;z-index:2147483500!important;inset:0!important;max-width:none!important;max-height:none!important;width:100vw!important;height:100dvh!important;margin:0!important;padding:0!important;border:0!important;box-sizing:border-box!important;isolation:isolate!important;background:#050505!important;visibility:visible!important;pointer-events:none!important;overflow:hidden!important;will-change:transform!important}
 .fleet-step-overlay::backdrop{background:transparent!important;pointer-events:none!important}
 .fleet-step-overlay::after{content:"";position:absolute;top:0;bottom:0;width:10px;opacity:.66;pointer-events:none;background:repeating-linear-gradient(180deg,#e5e8e7 0 1px,#050505 1px 3px);mask-image:linear-gradient(90deg,transparent,#000)}
 .fleet-step-overlay[data-phase="out"]::after{right:0;border-right:1px solid #edf0f0}
 .fleet-step-overlay[data-phase="out"]{animation:fleet-scan-out 165ms cubic-bezier(.36,.08,.35,1) both!important}
 .fleet-step-overlay[data-phase="in"]::after{left:0;mask-image:linear-gradient(90deg,#000,transparent);border-left:1px solid #edf0f0}
 .fleet-step-overlay[data-phase="in"]{animation:fleet-scan-in 235ms cubic-bezier(.25,.67,.32,1) both!important}
 @keyframes fleet-scan-out{from{transform:translate3d(-101%,0,0)}to{transform:translate3d(0,0,0)}}
 @keyframes fleet-scan-in{from{transform:translate3d(0,0,0)}to{transform:translate3d(101%,0,0)}}
 @media(prefers-reduced-motion:reduce),(forced-colors:active){.fleet-step-overlay{display:none!important}html[data-fleet-step="incoming"] body{visibility:visible!important}}
 `;document.head.append(css);
 function clearURL(){const u=new URL(location.href);if(u.searchParams.has('fleetstep'))history.replaceState(history.state,'',clean(u).href)}
 function clear(){clearTimeout(timer);overlay?.remove();overlay=null;running=false;delete root.dataset.fleetStep;clearURL()}
 function make(phase){const el=document.createElement('div');el.className='fleet-step-overlay';el.dataset.phase=phase;el.setAttribute('aria-hidden','true');if(typeof el.showPopover==='function')el.setAttribute('popover','manual');document.body.append(el);try{el.showPopover?.()}catch{document.querySelector('dialog[open].company-menu-dialog')?.close()}return el}
 document.addEventListener('DOMContentLoaded',()=>{if(!arrival||quiet.matches){clear();return}overlay=make('in');root.dataset.fleetStep='playing';overlay.addEventListener('animationend',e=>{if(e.target===overlay&&e.animationName==='fleet-scan-in')clear()});timer=setTimeout(clear,550)},{once:true});
 document.addEventListener('click',event=>{
  const a=event.target.closest?.('a[href]');if(!a||event.defaultPrevented||event.button!==0||event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||a.target||a.download||a.hasAttribute('data-no-fleet-step')||(a.matches('.lab-wheel-item')&&a.getAttribute('aria-current')!=='true'))return;
  let u;try{u=clean(new URL(a.href))}catch{return}if(!page(u)||u.pathname===here.pathname&&u.search===here.search)return;
  try{sessionStorage.setItem(key,JSON.stringify({to:u.pathname+u.search,at:Date.now()}))}catch{return}if(quiet.matches)return;event.preventDefault();event.stopImmediatePropagation();if(running)return;running=true;root.dataset.fleetStep='leaving';overlay=make('out');
  const dest=new URL(u.href);dest.searchParams.set('fleetstep','6');let moved=false;function navigate(){if(moved)return;moved=true;overlay.style.transform='translate3d(0,0,0)';location.assign(dest.href)}
  overlay.addEventListener('animationend',e=>{if(e.target===overlay&&e.animationName==='fleet-scan-out')navigate()});timer=setTimeout(navigate,260);
 },true);
 addEventListener('pageshow',e=>{if(e.persisted)clear()});
 addEventListener('pageswap',e=>e.viewTransition?.skipTransition());addEventListener('pagereveal',e=>e.viewTransition?.skipTransition());
})();