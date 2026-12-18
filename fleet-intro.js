(() => {
  const motion=matchMedia('(prefers-reduced-motion: reduce)');
  if(motion.matches)return;
  const knot=document.querySelector('.mast .brand-knot,.lab-mark .brand-knot');
  const base=document.querySelector('.mast .brand-word,.lab-mark-base');
  const suffix=document.querySelector('.mast .division-name,.lab-mark-division');
  if(!knot||!base)return;
  const fields=[base,suffix].filter(Boolean).map(e=>({name:e.textContent.trim(),style:getComputedStyle(e)}));
  function part(field,value){
    const e=document.createElement('span');
    const {fontFamily,fontSize,fontStyle,fontWeight,letterSpacing,color}=field.style;
    Object.assign(e.style,{fontFamily,fontSize,fontStyle,fontWeight,letterSpacing,color});
    e.textContent=value; return e;
  }
  const view=document.createElement('div'), title=document.createElement('div'), measure=document.createElement('div'), typed=document.createElement('div');
  view.className='fleet-intro';view.setAttribute('aria-hidden','true');
  const icon=knot.cloneNode(true);icon.classList.remove('brand-knot');icon.classList.add('fleet-intro-knot');
  title.className='fleet-intro-title';measure.className='fleet-intro-measure';typed.className='fleet-intro-typed';
  for(const f of fields)measure.append(part(f,f.name));
  title.append(measure,typed);view.append(icon,title);
  document.body.append(view);document.body.dataset.fleetOpening='1';
  const caret=document.createElement('i');caret.className='fleet-intro-caret';
  const text=fields.map(f=>f.name).join(' ');
  const start=performance.now();
  let revealing=false, frame=0, last=-1, timeout;
  function finish(){
    clearTimeout(frame);clearTimeout(timeout);
    delete document.body.dataset.fleetOpening;view.remove();
    window.removeEventListener('keydown',skip);motion.removeEventListener('change',finish);
  }
  function skip(e){if(e.key==='Escape')finish();}
  function draw(now){
    const t=now-start;
    const n=Math.max(0, Math.min(text.length,Math.floor((t-620)/135)));
    if(n!==last){
      let left=n;
      typed.replaceChildren();
      for(const f of fields){
        if(left<=0)break;
        typed.append(part(f,f.name.slice(0,left)));
        left-=f.name.length+1;
      }
      if(t>=580)typed.append(caret);
      last=n;
    }
    const fade=620+135*text.length+360;
    if(t>=fade&&!revealing){
      revealing=true;caret.remove();view.classList.add('fleet-intro-exit');
      document.body.dataset.fleetOpening='reveal';
    }
    if(t>=fade+600){finish();return;}
    frame=setTimeout(()=>draw(performance.now()),32);
  }
  window.addEventListener('keydown',skip);
  motion.addEventListener('change',finish,{once:true});
  frame=setTimeout(()=>draw(performance.now()),32);
  timeout=setTimeout(finish,4800);
})();
