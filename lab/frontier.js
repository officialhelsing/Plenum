;(() => {
  const link=document.getElementById('frontier-portrait-link');
  if(!link||typeof createImageBitmap!=='function')return;
  const view=document.createElement('dialog');
  view.className='lab-frontier-portrait';
  view.setAttribute('aria-label','Frontier portrait of Jesus');
  const close=document.createElement('button');
  close.type='button';
  close.setAttribute('aria-label','Close portrait and return to Plenum Lab');
  const pixels=document.createElement('canvas');
  pixels.setAttribute('aria-hidden','true');
  close.append(pixels);view.append(close);document.body.append(view);
  link.setAttribute('aria-haspopup','dialog');
  const motion=matchMedia('(prefers-reduced-motion: reduce)');
  const resolutions=[24,32,48,40,72,96,80,144,192,288,480,720];
  const tiles=Array.from({length:18*24},()=>Math.random());
  let image,loading=false,leaving=false,frame=0,level=0;
  const ctx=pixels.getContext('2d');
  if(!ctx)return;
  function paintGlitch(ctx, image, step) {
    // Match the rendered portrait's crop throughout the reveal and dismissal.
    const size = resolutions[step] ?? Math.max(image.width,image.height);
    const fit = matchMedia('(max-width:48rem), (hover:none) and (pointer:coarse)').matches ? Math.max : Math.min;
    const scale = size / fit(view.clientWidth, view.clientHeight);
    pixels.width = Math.round(view.clientWidth * scale);
    pixels.height = Math.round(view.clientHeight * scale);
    const {width, height} = pixels;
    const left = Math.floor((width - size) / 2);
    const top = Math.floor((height - size) / 2);
    ctx.fillStyle = '#000';
    ctx.fillRect(0, 0, width, height);
    ctx.drawImage(image, left, top, size, size);

    // Short horizontal tears settle as the picture comes into focus.
    const strength = 1 - step / (resolutions.length - 1);
    for (let band = 0; band < Math.round(7 * strength); band++) {
      const y = top + Math.floor(Math.random() * size);
      const thickness = Math.max(1, Math.round(size * strength * Math.random() * .065));
      const shift = Math.ceil(size * strength * (.02 + Math.random() * .13));
      const x = left + (band % 2 ? shift : -shift);
      ctx.drawImage(pixels, left, y, size, thickness, x, y, size, thickness);
      ctx.fillStyle = band % 2 ? 'rgba(0,220,255,.15)' : 'rgba(255,55,95,.15)';
      ctx.fillRect(x, y, size, thickness);
    }

    // Open the same tiles in reverse on the way back to the page.
    if (step < 6) {
      const w = width / 18;
      const h = height / 24;
      tiles.forEach((threshold, i) => {
        if (threshold > (step + 1) / 7) {
          ctx.clearRect(Math.floor(i % 18 * w), Math.floor(Math.floor(i / 18) * h), Math.ceil(w), Math.ceil(h));
        }
      });
    }
  }


  function render(reverse){
    cancelAnimationFrame(frame);
    const start=performance.now(),from=level;
    function tick(now){
      const elapsed=Math.floor((now-start)/40);
      const step=reverse?from-elapsed:elapsed;
      if(reverse&&(step<0||motion.matches)){view.close();return;}
      if(!reverse&&(step>=resolutions.length||motion.matches)){
        level=resolutions.length;paintGlitch(ctx,image,level);return;
      }
      level=step;paintGlitch(ctx,image,step);
      frame=requestAnimationFrame(tick);
    }
    tick(start);
  }
  function dismiss(){
    if(!view.open||leaving)return;
    leaving=true;
    render(true);
  }
  link.addEventListener('click',async event=>{
    if(event.button!==0||event.ctrlKey||event.metaKey||event.shiftKey||event.altKey)return;
    event.preventDefault();
    if(loading||view.open)return;
    loading=true;
    try{
      if(!image){
        const r=await fetch(new URL('../research/frontier-portrait.png',document.baseURI));
        if(!r.ok)throw Error('Portrait unavailable');
        image=await createImageBitmap(await r.blob());
      }
      view.showModal();leaving=false;level=0;render(false);
    }catch{location.assign(link.getAttribute('href'));}
    finally{loading=false;}
  });
  close.addEventListener('click',dismiss);
  view.addEventListener('cancel',event=>{event.preventDefault();dismiss();});
  view.addEventListener('close',()=>{cancelAnimationFrame(frame);link.focus({preventScroll:true});});
  addEventListener('resize',()=>{if(view.open&&!leaving&&level===resolutions.length)paintGlitch(ctx,image,level);});
})();

// Play ATHR once, then reveal the wordmark in the same centered stage.
(() => {
 const hero=document.querySelector('.frontier-hero'),video=hero?.querySelector('.frontier-film video');
 if(!hero||!video)return;
 const lockup=hero.querySelector('.lockup');
 const reduced=matchMedia('(prefers-reduced-motion: reduce)');
 let finished=false,crossfading=false,timer=0,fadeTimer=0,attempt=0;
 // ATHR preview: second 20% speed increase (1.44× original); original film remains unchanged.
 const speed=1.44;
 video.muted=true;video.defaultMuted=true;
 video.defaultPlaybackRate=speed;video.playbackRate=speed;
 hero.style.setProperty('--lab-handoff',`${1450/speed}ms`);
 const stopTimer=()=>{clearTimeout(timer);timer=0;};
 const finish=()=>{if(finished)return;finished=true;stopTimer();clearTimeout(fadeTimer);video.pause();hero.dataset.athr='done';};
 const crossfade=(keepPlaying=false)=>{
  if(finished||crossfading)return;
  if(reduced.matches){finish();return;}
  crossfading=true;stopTimer();if(!keepPlaying)video.pause();
  if(hero.dataset.athr==='playing')hero.dataset.athr='crossfade';
  else hero.dataset.athr='crossfade-fallback';
  const cssMs=Number.parseFloat(getComputedStyle(hero).getPropertyValue('--lab-handoff'));
  fadeTimer=setTimeout(finish,(Number.isFinite(cssMs)?cssMs:1450)+120);
 };
 const guard=()=>{stopTimer();if(!finished&&!crossfading&&!document.hidden)timer=setTimeout(crossfade,hero.dataset.athr==='playing'?5000:8500);};
 // The new film already contains a single joint particle dissolve.
 // Start the crossfade during the rendered dissolve, before the film goes dark.
 const dissolveTogether=mediaTime=>{
  if(finished||crossfading||document.hidden||document.body.dataset.fleetOpening==='1'||video.paused||video.seeking)return;
  if(Number.isFinite(video.duration)&&video.duration>6.6&&video.duration<7&&mediaTime>=5.70)crossfade(true);
 };
 function sync(){
  if(finished)return;
  if(reduced.matches){finish();return;}
  if(crossfading)return;
  if(document.hidden||document.body.dataset.fleetOpening==='1'){++attempt;stopTimer();video.pause();return;}
  if(!video.getAttribute('src'))video.src=video.dataset.src;
  video.playbackRate=speed;
  guard();
  const thisAttempt=++attempt;
  video.play().catch(error=>{
   // A previous play promise can reject after the opening releases the video.
   if(thisAttempt!==attempt||error?.name==='AbortError')return;
   if(!document.hidden&&document.body.dataset.fleetOpening!=='1')crossfade();
  });
 }
 lockup?.addEventListener('animationend',event=>{
  if(crossfading&&event.target===lockup&&event.animationName==='lab-wordmark-arrive')finish();
 });
 video.addEventListener('playing',()=>{if(!finished&&!crossfading){hero.dataset.athr='playing';guard();}});
 video.addEventListener('timeupdate',()=>{guard();dissolveTogether(video.currentTime);});
 if(typeof video.requestVideoFrameCallback==='function'){
  const frame=(_,metadata)=>{
   dissolveTogether(metadata.mediaTime);
   if(!finished&&!crossfading)video.requestVideoFrameCallback(frame);
  };
  video.requestVideoFrameCallback(frame);
 }
 video.addEventListener('ended',()=>crossfade(),{once:true});
 video.addEventListener('error',()=>crossfade(),{once:true});
 new MutationObserver(sync).observe(document.body,{attributes:true,attributeFilter:['data-fleet-opening']});
 document.addEventListener('visibilitychange',sync);
 reduced.addEventListener('change',sync);
 sync();
})();
