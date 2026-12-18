(() => {
  const motion=matchMedia('(prefers-reduced-motion: reduce)');
  if(motion.matches)return;
  const base=document.querySelector('.mast .brand-word,.lab-mark-base');
  const suffix=document.querySelector('.mast .division-name,.lab-mark-division');
  if(!base)return;
  const fields=[base,suffix].filter(Boolean).map(e=>({name:e.textContent.trim(),style:getComputedStyle(e)}));
  function part(field,value){
    const e=document.createElement('span');
    const {fontFamily,fontSize,fontStyle,fontWeight,letterSpacing,color}=field.style;
    Object.assign(e.style,{fontFamily,fontSize,fontStyle,fontWeight,letterSpacing,color});
    e.textContent=value; return e;
  }
  const view=document.createElement('div'), title=document.createElement('div'), measure=document.createElement('div'), typed=document.createElement('div');
  view.className='fleet-intro';view.setAttribute('aria-hidden','true');
  title.className='fleet-intro-title';measure.className='fleet-intro-measure';typed.className='fleet-intro-typed';
  for(const f of fields)measure.append(part(f,f.name));
  const knot=document.createElement('span');knot.className='fleet-intro-mark';
  knot.innerHTML='<svg class="fleet-intro-knot" aria-hidden="true" focusable="false" width="28" height="28" viewBox="0 0 36 36" fill="none" stroke="currentColor" stroke-width="2.15" stroke-linecap="round"><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(90 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(180 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(270 18 18)"/></svg>';
  title.append(measure,typed);view.append(knot,title);
  document.body.append(view);document.body.dataset.fleetOpening='1';
  const caret=document.createElement('i');caret.className='fleet-intro-caret';
  const text=fields.map(f=>f.name).join(' ');
  const start=performance.now(), eraseAt=550+135*text.length+550;
  let fadingMark=false, revealing=false, frame=0, last=-1, timeout;
  function finish(){
    clearTimeout(frame);clearTimeout(timeout);
    delete document.body.dataset.fleetOpening;view.remove();
    window.removeEventListener('keydown',skip);motion.removeEventListener('change',finish);
  }
  function skip(e){if(e.key==='Escape')finish();}
  function draw(now){
    const t=now-start;
    const entered=Math.max(0,Math.min(text.length,Math.floor((t-550)/135)));
    const erased=Math.max(0,Math.min(text.length,Math.floor((t-eraseAt)/94)));
    const n=entered-erased;
    if(n!==last){
      let left=n;
      typed.replaceChildren();
      for(const f of fields){
        if(left<=0)break;
        typed.append(part(f,f.name.slice(0,left)));
        left-=f.name.length+1;
      }
      typed.append(caret);
      last=n;
    }
    const erasedAt=eraseAt+94*text.length;
    if(t>=erasedAt&&!fadingMark){fadingMark=true;caret.remove();view.classList.add('fleet-intro-mark-exit');}
    const fade=erasedAt+420;
    if(t>=fade&&!revealing){
      revealing=true;caret.remove();view.classList.add('fleet-intro-exit');
      document.body.dataset.fleetOpening='reveal';
    }
    if(t>=fade+900){finish();return;}
    frame=setTimeout(()=>draw(performance.now()),32);
  }
  window.addEventListener('keydown',skip);
  motion.addEventListener('change',finish,{once:true});
  frame=setTimeout(()=>draw(performance.now()),32);
  timeout=setTimeout(finish,eraseAt+94*text.length+1600);
})();
