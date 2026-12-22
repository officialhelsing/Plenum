(() => {
  const motion=matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  const root=document.documentElement, speed=1.2;
  const releasePreflight=()=>{if(root.dataset.fleetPreflight==='1')root.dataset.fleetPreflight='done';};
  if(motion.matches||root.dataset.fleetPreflight==='expired'){releasePreflight();return;}
  const base=document.querySelector('.mast .brand-word,.lab-mark-base');
  const nested=base?.querySelector(':scope > .brand-division');
  const suffix=nested||document.querySelector('.mast .division-name,.lab-mark-division');
  if(!base||(!suffix&&root.hasAttribute('data-entered'))){releasePreflight();return;}
  const baseName=nested?Array.from(base.childNodes).filter(n=>n.nodeType===3).map(n=>n.textContent).join('').trim():base.textContent.trim();
  const fields=[{name:baseName,style:getComputedStyle(base)}];
  if(suffix)fields.push({name:suffix.textContent.trim(),style:getComputedStyle(suffix)});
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
  title.append(measure,typed);view.append(title);
  document.body.append(view);document.body.dataset.fleetOpening='1';releasePreflight();
  const caret=document.createElement('i');caret.className='fleet-intro-caret';
  const text=fields.map(f=>f.name).join(' ');
  const start=performance.now(), eraseAt=550+135*text.length+550;
  let revealing=false, frame=0, last=-1, timeout;
  function finish(){
    clearTimeout(frame);clearTimeout(timeout);
    releasePreflight();delete document.body.dataset.fleetOpening;view.remove();
    window.removeEventListener('keydown',skip);motion.removeEventListener('change',finish);
  }
  function skip(e){if(e.key==='Escape')finish();}
  function draw(now){
    const t=(now-start)*speed;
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
    const fade=eraseAt+94*text.length+170;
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
  timeout=setTimeout(finish,(eraseAt+94*text.length+1350)/speed);
})();
