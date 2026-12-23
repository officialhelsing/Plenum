/* Native, same-origin browser view transitions; no artificial overlay or delayed navigation. */
(()=>{
 const root=document.documentElement,key='plenum-fleet-native-v4',quiet=matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
 const page=u=>u.origin===location.origin&&/^\/(?:Plenum|Plum|Suprastition|EMBR)(?:\/|$)/i.test(u.pathname)&&(/\/$|\.html$/i.test(u.pathname));
 const here=new URL(location.href);
 try{const m=JSON.parse(sessionStorage.getItem(key)||'null');if(m&&m.to===here.pathname+here.search&&Date.now()-m.at<10000){root.dataset.fleetStep='incoming';sessionStorage.removeItem(key)}}catch{}
 const css=document.createElement('style');css.id='fleet-native-transition';
 css.textContent=`
 @view-transition { navigation:auto }
 header.mast{view-transition-name:fleet-mast}
 ::view-transition-group(root),::view-transition-group(fleet-mast){animation-duration:350ms!important;animation-timing-function:cubic-bezier(.22,.61,.36,1)!important}
 ::view-transition-image-pair(root),::view-transition-image-pair(fleet-mast){isolation:isolate}
 ::view-transition-old(root){animation:fleet-native-out 350ms cubic-bezier(.22,.61,.36,1) both!important;z-index:2;mix-blend-mode:normal}
 ::view-transition-new(root){animation:fleet-native-in 350ms cubic-bezier(.22,.61,.36,1) both!important;z-index:1;mix-blend-mode:normal}
 ::view-transition-old(fleet-mast){animation:fleet-native-out 250ms ease both!important;mix-blend-mode:normal;z-index:2}
 ::view-transition-new(fleet-mast){animation:none!important;mix-blend-mode:normal;z-index:1}
 @keyframes fleet-native-out{from{opacity:1}to{opacity:0}}
 @keyframes fleet-native-in{from{opacity:1;transform:translateY(5px)}to{opacity:1;transform:translateY(0)}}
 @media(prefers-reduced-motion:reduce),(forced-colors:active){@view-transition{navigation:none}header.mast{view-transition-name:none}}
 `;document.head.append(css);
 document.addEventListener('click',event=>{
  const a=event.target.closest?.('a[href]');if(!a||event.defaultPrevented||event.button!==0||event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||a.target||a.download||a.hasAttribute('data-no-fleet-step')||(a.matches('.lab-wheel-item')&&a.getAttribute('aria-current')!=='true'))return;
  let u;try{u=new URL(a.href)}catch{return}if(!page(u)||u.pathname===here.pathname&&u.search===here.search)return;
  try{sessionStorage.setItem(key,JSON.stringify({to:u.pathname+u.search,at:Date.now()}))}catch{}
 },true);
 function clear(){delete root.dataset.fleetStep}
 document.addEventListener('DOMContentLoaded',clear,{once:true});
 addEventListener('pageshow',e=>{if(e.persisted)clear()});
 addEventListener('pageswap',e=>{if(quiet.matches)e.viewTransition?.skipTransition()});
 addEventListener('pagereveal',e=>{if(quiet.matches)e.viewTransition?.skipTransition()});
})();