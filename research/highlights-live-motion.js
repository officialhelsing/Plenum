(() => {
  'use strict';

  // The paper list and its timer do not require a graphics context.
  let screen,layer,engrave,pigments={},artUnavailable=false;
  const selected = document.querySelector('.recent');
  const art = [...selected.querySelectorAll('[data-illustration] canvas')];
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const inside = new Set();
  const sizes = new Map();
  const tau = 2 * Math.PI;
  const clamp = x => Math.min(1, Math.max(0, x));
  let elapsed = 0;
  let lastFrame = 0;
  let frameId;
  let bits = 11;
  let colors;

  const cards = [...selected.querySelectorAll('.selected-paper')];
  const prefix = new URL('./', location.href);
  function local(raw) {
    if (!raw) throw Error('Missing research link');
    const url = new URL(raw,prefix);
    if (!url.href.startsWith(prefix.href)) throw Error('Unexpected catalogue link');
    return raw;
  }
  const papers = new Map();
  const starterCardDetails={"boolean-complexity-rigidity-iii":"Volume III, Recovering Short Descriptions from Binary Samples, examines the problem of recovering a hidden polynomial from noisy binary observations under the stated short-seed generation condition. The 18-page volume is part of the Boolean Complexity Rigidity sequence, following the space-cost analysis of one-pass circuit recognition and preceding the rank criterion for simultaneous failure. It is a restricted recovery result, not a resolution of the open Common-Miss conjecture.","branching-programs-for-large-circuit-size":"Lean checks the matching size bounds, the deterministic result for both answer conventions and a lower bound for partial recognition. The order of queries can depend on the path. The repeat limit applies even to paths with contradictory answers. These results concern graph size and leave unrestricted running time open. The ZIP includes all 75 Lean modules, dependency versions and replay instructions. The editable manuscript is attached to the PDF.","flat-bias-conjecture":"The conjecture is open. The paper proves the bound in dimensions three and five and for a restricted Walsh spectrum. It constructs colorings attaining the three-quarters bound and studies prescribed positive entries. Lean checks the sum-of-squares obstruction, two spectral inequalities and parts of the construction. The accompanying replay bundle includes Lean modules and verification instructions."};
  function read(source,id,featured) {
    const link=source.querySelector(featured?'h3 a':'h2 a');
    const time=source.querySelector('time');
    const pdf=source.querySelector(featured?'.sample-links a':'.record-actions a[href$=".pdf"]');
    const body=source.querySelector(featured?'p':'.result');
    const href=local(link.getAttribute('href'));
    const monograph=href.startsWith('monographs/');
    const label=featured ? source.querySelector('.highlight-meta span').textContent
      : id==='sparse-audit-conjecture' ? 'Disproved conjecture'
      : id==='sparse-audit-disproof' ? 'Counterexample'
      : id.endsWith('-conjecture') || body.textContent.startsWith('Flagship conjecture (open)') ? 'Open conjecture' : 'Research';
    const paper={id,href,title:link.textContent.trim(),date:time.textContent.trim(),
      published:time.dateTime,pdf:local(pdf.getAttribute('href')),body:body.cloneNode(true),label,
      evidence:monograph?'p-vs-np.html#monographs':href+'#proof',
      catalogue:monograph?null:'papers.html#paper-'+id};
    if(!papers.has(id))papers.set(id,paper);
    const existing=papers.get(id);
    const detail=featured ? starterCardDetails[id] : source.querySelector('.evidence > p')?.textContent.trim();
    if(detail)existing.cardDetail=detail;
    return existing;
  }
  // Start with the six editorially selected titles, then advance through
  // the entire catalogue in coherent groups of six without on-screen repeats.
  const chosen=['boolean-complexity-rigidity-iii','branching-programs-for-large-circuit-size','flat-bias-conjecture','two-forbidden-words','sparse-audit-disproof','finite-determination'];
  cards.forEach((card,i)=>read(card,chosen[i],true));
  const selectedGrid=selected.querySelector('.selected-papers');
  let featuredOffset=0;
  function selectionIds(){
    const pinned=chosen.filter(id=>papers.has(id));
    return [...pinned,...Array.from(papers.keys()).filter(id=>!pinned.includes(id))];
  }
  function renderSelection(offset=featuredOffset,animateArt=false){
    const ids=selectionIds();
    featuredOffset=offset%ids.length;
    cards.forEach((card,index)=>{
      renderCard(card,papers.get(ids[(featuredOffset+index)%ids.length]));
      if(animateArt)paint(card.querySelector('canvas'));
    });
  }
  function setArt(host,p) {
    host.dataset.illustration=p.id;
    if(artUnavailable)host.querySelector('canvas').classList.toggle('no-graphic',!images[p.id]);
    host.style.setProperty('--tint','var(--'+(pigments[p.id]||'ice')+')');
    host.querySelector('canvas').setAttribute('aria-hidden','true');
  }
  function link(href,text,title) {
    const a=document.createElement('a');a.className='text-link';a.href=href;
    a.textContent=text;a.setAttribute('aria-label',text+': '+title);
    return a;
  }
  function summary(dest,p) {
    // Preserve the two linked updates between the conjecture and its disproof.
    dest.replaceChildren(...Array.from(p.body.childNodes,n=>
      n.nodeName==='A'?link(local(n.getAttribute('href')),n.textContent,n.textContent):document.createTextNode(n.textContent)));
  }
  function renderCard(card,p) {
    setArt(card,p);
    const heading=card.querySelector('h3 a'),date=card.querySelector('time');
    heading.textContent=p.title;heading.href=p.href;
    date.textContent=p.date;date.dateTime=p.published;
    card.querySelector('.highlight-meta span').textContent=p.label;
    const excerpt=card.querySelector('p');
    summary(excerpt,p);
    if(p.cardDetail){
      const detail=document.createElement('span');
      detail.className='desktop-card-detail';
      detail.textContent=' '+p.cardDetail;
      excerpt.append(detail);
    }
    const actions=card.querySelector('.sample-links');
    actions.replaceChildren(link(p.pdf,'Read PDF',p.title),link(p.evidence,p.catalogue?'Evidence':'Series',p.title));
    if(p.catalogue)actions.append(link(p.catalogue,'Catalogue',p.title));
  }
  // Measure the tallest of every published card at the current viewport;
  // the two/three grid rows remain evenly sized across a rotation.
  let measured='';
  function reserve() {
    const key=cards[0].clientWidth+':'+innerWidth+':'+innerHeight;
    if(measured===key)return;
    measured=key;
    const box=document.createElement('div');box.className='sizing';box.inert=true;
    box.setAttribute('aria-hidden','true');box.style.width=cards[0].clientWidth+'px';
    const shots=[];
    for(const p of papers.values()){const c=cards[0].cloneNode(true);renderCard(c,p);shots.push(c)}
    box.replaceChildren(...shots);selected.append(box);
    const tallest=Math.max(...shots.map(el=>el.offsetHeight));
    box.remove();
    selected.style.setProperty('--card-block',tallest+'px');
  }
  async function loadPapers() {
    const controller=new AbortController();
    const timeout=setTimeout(()=>controller.abort(),7000);
    try {
      const response=await fetch('papers.html',{credentials:'same-origin',signal:controller.signal});
      if(!response.ok)throw Error('Catalogue '+response.status);
      const page=new DOMParser().parseFromString(await response.text(),'text/html');
      const records=page.querySelectorAll('.records .record');
      if(!records.length)throw Error('No published records');
      for(const el of records)read(el,el.id.replace(/^paper-/,''),false);
    } catch {
      // A timeout must not turn the two mobile galleries into static cards.
      for(const id of papers.keys())if(!chosen.includes(id))papers.delete(id);
    } finally {clearTimeout(timeout)}
    renderSelection(0);
    selected.dataset.poolSize=papers.size;
    attachRotations();
    selected.dispatchEvent(new CustomEvent('research-index',{detail:[...papers.values()]}));
    reserve();
    // Recheck the reserved heights if the first pass used a fallback font.
    if(document.fonts.status==="loading")document.fonts.ready.then(()=>{measured="";reserve()});
    // Measure after the width change so the height update is outside the observer delivery.
    new ResizeObserver(()=>requestAnimationFrame(reserve)).observe(selected.querySelector('.selected-papers'));
  }
  // Custom properties can contain light-dark(), which needs a resolved color on canvas.
  function readColors() {
    const style = getComputedStyle(selected.querySelector('.selected-papers'));
    const probe = document.createElement('span');
    selected.querySelector('.selected-papers').append(probe);
    colors = {};
    for (const name of ['paper','ink','muted','ice','violet','amber','jade','rose']) {
      probe.style.color = style.getPropertyValue('--'+name);
      colors[name] = getComputedStyle(probe).color;
    }
    probe.remove();
  }

  function point(ctx, x, y, r, color, opacity = 1) {
    ctx.globalAlpha = clamp(opacity);
    ctx.fillStyle = color;
    ctx.beginPath();
    ctx.arc(x,y,r,0,tau);
    ctx.fill();
    ctx.globalAlpha = 1;
  }
  function line(ctx, x, y, u, v, color, opacity = 1, width = 1) {
    ctx.globalAlpha = opacity;
    ctx.lineWidth = width;
    ctx.strokeStyle = color;
    ctx.beginPath();
    ctx.moveTo(x,y);
    ctx.lineTo(u,v);
    ctx.stroke();
    ctx.globalAlpha = 1;
  }
  function center(ctx, w, h, width, height) {
    const scale = Math.min(w/width, h/height);
    ctx.translate(w/2,h/2);
    ctx.scale(scale,scale);
  }

  // Editorial illustrations. The examples below have their own, literal data.
  function samples(ctx, t) {
    for (let j=0; j<64; j++) {
      const a = tau*j/64 + t*.22;
      const y = 46*Math.cos(a), z = 44*Math.sin(a+.82+.32*Math.sin(.44*t));
      ctx.beginPath();
      ctx.moveTo(-151, y*.63);
      ctx.bezierCurveTo(-70, y*2.25, 70, z*2.45, 151, z*.62);
      ctx.strokeStyle = colors.ice;
      ctx.lineWidth = .83;
      ctx.globalAlpha = .55+.2*Math.cos(a);
      ctx.stroke();
      point(ctx,-151,y*.63,1.04,colors.ice,.7);
      point(ctx,151,z*.62,1.04,colors.ice,.75);
    }
    for (let j=0; j<8; j++) point(ctx,-119+j*34,8*Math.sin(t+j),1.65,colors.ink,.9);
  }
  function branches(ctx,t) {
    const sizes = [1,3,8,13,8,3,1];
    const xy = (d,j) => [-144+48*d, (j-(sizes[d]-1)/2)*Math.min(31,152/sizes[d])];
    const path = sizes.map((size,d) => xy(d,Math.floor(size*(.5+.31*Math.sin(Math.floor(t/4)*1.7+d*1.83)))));
    for (let d=0; d<6; d++) {
      for (let j=0; j<sizes[d]; j++) {
        for (let k=0; k<sizes[d+1]; k++) {
          const distance = Math.abs((j+.5)/sizes[d]-(k+.5)/sizes[d+1]);
          if (distance<.52 || j+k===6)
            line(ctx,...xy(d,j),...xy(d+1,k),colors.violet,.2+.08*Math.sin(t+j*.6+k),.88);
        }
      }
      line(ctx,...path[d],...path[d+1],colors.ink,.92,1.35);
    }
    sizes.forEach((size,d)=>{
      for (let j=0; j<size; j++) {
        point(ctx,...xy(d,j),3.4,colors.paper);
        point(ctx,...xy(d,j),2.45,colors.violet);
      }
    });
    path.forEach(p=>point(ctx,...p,3.6,colors.ink));
    const progress = 6*((t/4)%1), k = Math.floor(progress);
    const loc = path[k].map((v,i)=>v+(path[k+1][i]-v)*(progress-k));
    point(ctx,...loc,4.1,colors.violet);
  }
  function cube(ctx,t) {
    const vertices = [];
    for (let j=0;j<16;j++) {
      const a = j&1 ? 1:-1, b = j&2 ? 1:-1, z = j&4 ? 1:-1, d = j&8 ? 1:-1;
      const u = t*.15+.5, x = a*Math.cos(u)-z*Math.sin(u), v = z*Math.cos(u)+a*Math.sin(u);
      const y = b*Math.cos(.42)-v*Math.sin(.42), depth = b*Math.sin(.42)+v*Math.cos(.42);
      vertices.push([x*37+43*d+depth*11,y*37+12*d-depth*7]);
    }
    vertices.forEach((p,j)=>{
      for (let bit=1; bit<=8; bit*=2) {
        if (!(j&bit)) line(ctx,...p,...vertices[j|bit],colors.amber,.55);
      }
    });
    vertices.forEach((p,j)=>{
      point(ctx,...p,4.45,colors.amber);
      if ((j&3)===3) point(ctx,...p,3.15,colors.paper);
    });
  }

  function words(ctx,w,h,group,seconds) {
    // Matched ranks in the two counts. The amber point is a surplus of one,
    // not a claim that one set of strings contains the other.
    const morph = bits===10 ? 0 : clamp((seconds-1.6)/1.25);
    const angle = Math.PI*(3-Math.sqrt(5)), radius = Math.min(w,h)*.458;
    const total = bits===10 ? 354 : 608+group;
    ctx.translate(w/2,h/2);
    for (let j=0;j<total;j++) {
      const distance = Math.sqrt((j+.5)/(354+255*morph));
      const a = (j-608)*angle-.61;
      const x = Math.cos(a)*radius*distance, y = Math.sin(a)*radius*distance;
      if (j===608) {
        if (morph<1) continue;
        ctx.shadowColor = colors.amber;
        ctx.shadowBlur = 0;
        point(ctx,x,y,Math.max(3,radius*.032),colors.amber);
        ctx.strokeStyle = colors.amber;
        ctx.beginPath();
        ctx.arc(x,y,Math.max(7,radius*.073),0,tau);
        ctx.stroke();
      } else {
        const fade = j<354 ? 1 : clamp((354+255*morph-j)/10);
        if (!fade) continue;
        const r = Math.max(.95,radius*(.029-.005*morph))*(.93+.07*Math.cos(distance*9));
        ctx.globalAlpha=fade*(.78+.16*Math.sin(9*distance)+.06*Math.cos(4*a));
        ctx.fillStyle=colors.ink;
        ctx.fillRect(x-r,y-r,r*2,r*2);
        ctx.globalAlpha=1;
      }
    }
  }
  function simplex(ctx,w,h,seconds) {
    center(ctx,w,h,423,229);
    ctx.textAlign = 'center';
    ctx.font = '13px Consolas, monospace';
    const requests = [[1],[1],[2,3],[2,3],[4,5],[4,5],[6,7],[6,7]];
    requests.forEach((row,j)=>{
      const x = (j%4-1.5)*104, y = j<4 ? -57:57;
      const progress = clamp((seconds-j*.23)/.38);
      if (row.length===2) line(ctx,x-26,y,x-26+52*progress,y,colors.violet,.87,1.6);
      row.forEach((v,k)=>{
        const cx = x+(row.length===1 ? 0:k ? 26:-26);
        point(ctx,cx,y,19,colors.violet,.34+.58*progress);
        point(ctx,cx,y,17.7,colors.paper);
        ctx.fillStyle = colors.ink;
        ctx.fillText(v.toString(2).padStart(3,'0'),cx,y+4.5);
      });
      ctx.fillStyle = colors.violet;
      ctx.globalAlpha = progress;
      ctx.fillText('001',x,y+43);
      ctx.globalAlpha = 1;
    });
  }
  function bias(ctx,w,h,seconds) {
    center(ctx,w,h,355,236);
    const pos = i=>[(i%4-1.5)*76+(Math.floor(i/4)-1.5)*19,(Math.floor(i/4)-1.5)*60];
    for (let i=0;i<16;i++) {
      if (i%4<3) line(ctx,...pos(i),...pos(i+1),colors.muted,.28);
      if (i<12) line(ctx,...pos(i),...pos(i+4),colors.muted,.28);
    }
    for (let i=0;i<16;i++) {
      const [x,y] = pos(i);
      point(ctx,x,y,12,colors.muted);
      point(ctx,x,y,10.6,colors.paper);
      if (i%4!==3) point(ctx,x,y,12,colors.amber,clamp((seconds-i*.11)/.33));
      if (i===11 && seconds>2) {
        ctx.font = '16px Arial';
        ctx.textAlign = 'center';
        ctx.fillStyle = colors.ink;
        ctx.fillText('?',x,y+5);
      }
    }
  }

  const images = {samples,branches,cube,
    [chosen[0]]:samples,[chosen[1]]:branches,[chosen[2]]:cube};
  const diagrams = {simplex,bias};
  function paint(canvas) {
    if (!sizes.has(canvas)) return;
    try { paintFrame(canvas) } catch {
      // A mobile browser may deny pixel readback. Keep the drawing and
      // the publication usable even if character shading is unavailable.
      const item=sizes.get(canvas);
      if(item.print){fitDirect(canvas);return}
      sizes.delete(canvas);inside.delete(canvas);
      canvas.classList.add('no-graphic');
    }
  }
  function paintFrame(canvas) {
    const {ctx,w,h,print} = sizes.get(canvas);
    ctx.clearRect(0,0,w,h);
    ctx.save();
    const image = canvas.parentElement.dataset.illustration;
    if (image) {
      center(ctx,w,h,330,182);
      if(engrave)engrave(ctx,image,colors,elapsed);
      else if(images[image])images[image](ctx,elapsed);
      else {ctx.restore();if(artUnavailable)canvas.classList.add('no-graphic');return}
    }
    ctx.restore();
    if(print)print(ctx.canvas,w,h,devicePixelRatio||1,document.documentElement.dataset.theme==='light');
  }
  function fit(canvas) {
    try { initialize(canvas,false) } catch {fitDirect(canvas)}
  }
  function fitDirect(canvas) {
    try { initialize(canvas,true) } catch {
      sizes.delete(canvas);inside.delete(canvas);
      canvas.classList.add('no-graphic');
    }
  }
  function initialize(canvas,direct) {
    const {width:w,height:h} = canvas.getBoundingClientRect();
    if (!w || !h) return;
    const ratio = Math.min(devicePixelRatio || 1,2);
    const image=canvas.parentElement.dataset.illustration;
    if(image&&!images[image]&&!engrave){
      if(artUnavailable)canvas.classList.add('no-graphic');
      return;
    }
    canvas.classList.remove('no-graphic');
    const art=false; // paper-specific diagrams use direct monospace labels
    const source=art?layer():canvas;
    source.width = Math.round(w*ratio);
    source.height = Math.round(h*ratio);
    const ctx = source.getContext('2d');
    if(!ctx)throw Error('No drawing surface');
    ctx.scale(ratio,ratio);
    sizes.set(canvas,{ctx,w,h,print:art?screen(canvas,'line'):null});
    paint(canvas);
  }
  function playingArt() {
    return !reduced.matches && art.some(canvas=>inside.has(canvas));
  }
  function tick(now) {
    frameId = null;
    if (document.hidden || document.documentElement.hasAttribute("data-research-scrolling") || document.querySelector("#find-papers[open]")) {lastFrame=0;return;}
    const showArt = playingArt();
    if (!showArt) {
      lastFrame = 0;
      return;
    }
    frameId = requestAnimationFrame(tick);
    if (now-lastFrame<(matchMedia('(pointer:coarse)').matches?82:55)) return;
    const dt = lastFrame ? Math.min((now-lastFrame)/1000,.15):0;
    lastFrame = now;
    if (showArt) {
      elapsed += dt;
      for (const canvas of art) if (inside.has(canvas)) paint(canvas);
    }
  }
  document.addEventListener("research-search",wake);
  document.addEventListener("research-scroll-state",wake);
  function wake() {
    if (!document.hidden && frameId==null) frameId = requestAnimationFrame(tick);
  }
  readColors();
  selected.classList.add('is-ready');
  const resize = new ResizeObserver(entries=>{
    requestAnimationFrame(()=>entries.forEach(({target})=>fit(target)));
  });
  const visibility = new IntersectionObserver(entries=>{
    for (const {target,isIntersecting} of entries) {
      if (isIntersecting) inside.add(target);
      else inside.delete(target);
    }
    wake();
  });
  for (const canvas of art) { visibility.observe(canvas); resize.observe(canvas); }
  new MutationObserver(()=>{
    readColors();
    sizes.forEach((_,canvas)=>paint(canvas));
  }).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
  reduced.addEventListener('change',wake);
  document.addEventListener('visibilitychange',()=>{
    if (document.hidden) {
      cancelAnimationFrame(frameId);
      frameId = null;
      lastFrame = 0;
    } else wake();
  });
  // A single uninterrupted six-card deck, with a reading hold and no
  // visible navigation controls. Releasing the pointer restarts the dwell.
  function attachRotations() {
    const dwell=10500, fade=480;
    let visible=false,pressed=false,start=performance.now(),fading=false,timer;
    const reset=()=>{start=performance.now();fading=false;selectedGrid.classList.remove('turning');};
    function active(){return visible&&!document.hidden&&!reduced.matches&&!document.documentElement.hasAttribute('data-research-scrolling')&&!document.querySelector('#find-papers[open]')&&selectionIds().length>cards.length}
    function held(){
      const focus=document.activeElement,sel=getSelection();
      return pressed || (focus&&selectedGrid.contains(focus)&&focus.matches(':focus-visible')) ||
        (matchMedia('(hover:hover) and (pointer:fine)').matches&&!!selectedGrid.querySelector('.selected-paper:hover')) ||
        (sel&&!sel.isCollapsed&&sel.containsNode?.(selectedGrid,true));
    }
    function check(){
      if(!active())return;
      const now=performance.now();
      if(held()){reset();return;}
      if(fading&&now-start>=fade){try{renderSelection(featuredOffset+cards.length,true)}finally{reset();}}
      else if(!fading&&now-start>=dwell){selectedGrid.classList.add('turning');start=now;fading=true;}
    }
    function restart(){reset();clearInterval(timer);if(active())timer=setInterval(check,85);}
    new IntersectionObserver(entries=>{visible=entries.some(e=>e.isIntersecting);restart()}).observe(selectedGrid);
    selectedGrid.addEventListener('pointerdown',e=>{if(e.isPrimary){pressed=true;reset();}});
    selectedGrid.addEventListener('focusin',reset);
    selectedGrid.addEventListener('click',reset);
    function release(){if(pressed){pressed=false;reset();}}
    for(const event of ['pointerup','pointercancel','touchend','touchcancel','blur'])window.addEventListener(event,release,{capture:true,passive:true});
    for(const event of ['visibilitychange','research-search','research-scroll-state'])document.addEventListener(event,restart);
    window.addEventListener('pageshow',()=>{release();restart()});
    reduced.addEventListener('change',restart);
  }

  // The whole preview is a pointer hit area. Keep the native title/paper
  // link as the keyboard destination; independent evidence and PDF links,
  // interactive diagram buttons, and deliberate text selection still win.
  function activateCard(event,root,cardSelector,primarySelector){
    if(event.defaultPrevented || !(event.target instanceof Element))return;
    if(event.type==='click'&&event.button!==0 || event.type==='auxclick'&&event.button!==1)return;
    const card=event.target.closest(cardSelector);
    if(!card||!root.contains(card)||card.hidden||event.target.closest('a,button,input,select,textarea,[role="button"],[contenteditable]'))return;
    const sel=getSelection();
    if(sel&&!sel.isCollapsed&&sel.containsNode?.(card,true))return;
    const destination=card.querySelector(primarySelector);
    if(!destination)return;
    if(event.type==='auxclick'||event.metaKey||event.ctrlKey||event.shiftKey){
      event.preventDefault();window.open(destination.href,'_blank','noopener');
    }else destination.click();
  }
  for(const event of ['click','auxclick']){
    selectedGrid.addEventListener(event,e=>activateCard(e,selectedGrid,'.selected-paper','h3 a'));
  }

  loadPapers().catch(error=>console.warn('Showing the original research selection.',error));
  // Load optional shading separately from navigation and card changes.
  Promise.all([import('./character-screen.js'),import('./paper-diagrams-live.js')]).then(([glyphs,artwork])=>{
    ({screen,layer}=glyphs);({engrave,pigments}=artwork);
    art.forEach(canvas=>fit(canvas));wake();
  }).catch(()=>{
    artUnavailable=true;
    art.forEach(fit);
  });
})();
