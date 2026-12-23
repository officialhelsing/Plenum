/* Consistent, deliberately visible soft transition on every browser. */
(()=>{
 const root=document.documentElement,key='plenum-fleet-native-v4',quiet=matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
 const page=u=>u.origin===location.origin&&/^\/(?:Plenum|Plum|Suprastition|EMBR)(?:\/|$)/i.test(u.pathname)&&(/\/$|\.html$/i.test(u.pathname));
 const clean=u=>{const v=new URL(u.href);v.searchParams.delete('fleetstep');return v};
 const here=clean(new URL(location.href));let arrival=false,running=false,timer=0;
 try{const m=JSON.parse(sessionStorage.getItem(key)||'null');arrival=!!m&&m.to===here.pathname+here.search&&Date.now()-m.at<10000;if(arrival){sessionStorage.removeItem(key);root.dataset.fleetStep='incoming'}}catch{}
 const css=document.createElement('style');css.id='fleet-native-transition';
 css.textContent=`
 @view-transition { navigation:none }
 html[data-fleet-step="leaving"] main,html[data-fleet-step="leaving"] dialog[open].company-menu-dialog{animation:fleet-soft-leave 150ms cubic-bezier(.4,0,.7,.2) both!important}
 html[data-fleet-step="incoming"] main{animation:fleet-soft-arrive 360ms cubic-bezier(.16,.8,.25,1) both!important}
 @keyframes fleet-soft-leave{from{opacity:1;translate:0 0}to{opacity:.28;translate:0 -5px}}
 @keyframes fleet-soft-arrive{from{opacity:.28;translate:0 9px}to{opacity:1;translate:0 0}}
 @media(prefers-reduced-motion:reduce),(forced-colors:active){html[data-fleet-step] main,html[data-fleet-step] dialog[open].company-menu-dialog{animation:none!important}}
 `;document.head.append(css);
 function clear(){clearTimeout(timer);running=false;delete root.dataset.fleetStep;const u=new URL(location.href);if(u.searchParams.has('fleetstep'))history.replaceState(history.state,'',clean(u).href)}
 document.addEventListener('DOMContentLoaded',()=>{if(arrival&&!quiet.matches){timer=setTimeout(clear,700);const m=document.querySelector('main');m?.addEventListener('animationend',e=>{if(e.target===m&&e.animationName==='fleet-soft-arrive')clear()})}else clear()},{once:true});
 document.addEventListener('click',event=>{
  const a=event.target.closest?.('a[href]');if(!a||event.defaultPrevented||event.button!==0||event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||a.target||a.download||a.hasAttribute('data-no-fleet-step')||(a.matches('.lab-wheel-item')&&a.getAttribute('aria-current')!=='true'))return;
  let u;try{u=clean(new URL(a.href))}catch{return}if(!page(u)||u.pathname===here.pathname&&u.search===here.search)return;
  try{sessionStorage.setItem(key,JSON.stringify({to:u.pathname+u.search,at:Date.now()}))}catch{return}
  if(quiet.matches)return;
  event.preventDefault();event.stopImmediatePropagation();if(running)return;running=true;root.dataset.fleetStep='leaving';
  const dest=new URL(u.href);dest.searchParams.set('fleetstep','5');timer=setTimeout(()=>location.assign(dest.href),150);
 },true);
 addEventListener('pageshow',e=>{if(e.persisted)clear()});
 addEventListener('pageswap',e=>e.viewTransition?.skipTransition());
 addEventListener('pagereveal',e=>e.viewTransition?.skipTransition());
})();