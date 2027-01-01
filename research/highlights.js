(() => {
  'use strict';

  const selected = document.querySelector('.recent');
  const findings = document.querySelector('#findings');
  const articles = [...findings.querySelectorAll('[data-finding]')];
  const art = [...selected.querySelectorAll('[data-illustration] canvas')];
  const next = findings.querySelector('[data-next-finding]');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const inside = new Set();
  const sizes = new Map();
  const tau = 2 * Math.PI;
  const clamp = x => Math.min(1, Math.max(0, x));
  let current = 0;
  let elapsed = 0;
  let playback = null;
  let lastFrame = 0;
  let frameId;
  let bits = 11;
  let colors;

  const cards = [...selected.querySelectorAll('.selected-paper')];
  const safeLink = raw => {
    try { const u = new URL(raw, location.href); return u.origin===location.origin && u.pathname.startsWith(new URL('./',location.href).pathname) ? u.href : null; }
    catch { return null; }
  };
  const randomOrder = arr => {
    const a = [...arr];
    for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]]}
    return a;
  };
  let paperPool = cards.map(card=>({
    title:card.querySelector('h3').textContent.trim(),
    href:card.querySelector('h3 a').href,
    date:card.querySelector('time').textContent,
    published:card.querySelector('time').dateTime,
    description:card.querySelector('p').textContent,
    kind:card.querySelector('.highlight-meta span').textContent,
    pdf:card.querySelector('.sample-links a').href,
    evidence:card.querySelector('.sample-links a:nth-child(2)').href,
    evidenceLabel:card.querySelector('.sample-links a:nth-child(2)').textContent
  }));
  let paperBag = [], shownPapers = new Set(), storyBag = [], touchUntil = new Map();
  function nextPapers() {
    const need=cards.length, names=new Set(), picks=[];
    while(picks.length<need) {
      if(!paperBag.length) paperBag=randomOrder(paperPool);
      let at=paperBag.findIndex(p=>!names.has(p.title)&&(!shownPapers.has(p.title)||paperPool.length<need*2));
      if(at<0) at=paperBag.findIndex(p=>!names.has(p.title));
      if(at<0) {paperBag=[];continue}
      const [p]=paperBag.splice(at,1);names.add(p.title);picks.push(p);
    }
    return picks;
  }
  function showPapers() {
    const picks=nextPapers();
    cards.forEach((card,i)=>{
      const p=picks[i], heading=card.querySelector('h3 a'), date=card.querySelector('time'), links=card.querySelectorAll('.sample-links a');
      heading.textContent=p.title; heading.href=p.href;
      date.textContent=p.date; date.dateTime=p.published;
      card.querySelector('.highlight-meta span').textContent=p.kind;card.querySelector('p').textContent=p.description;
      links[0].href=p.pdf; links[0].setAttribute('aria-label','Read PDF: '+p.title);
      links[1].href=p.evidence; links[1].textContent=p.evidenceLabel; links[1].setAttribute('aria-label',p.evidenceLabel+': '+p.title);
    });
    shownPapers=new Set(picks.map(p=>p.title));
  }
  async function loadPapers() {
    try {
      const response=await fetch('papers.html',{credentials:'same-origin'});
      if(!response.ok) return;
      const catalogue=new DOMParser().parseFromString(await response.text(),'text/html');
      const additional=[...catalogue.querySelectorAll('.records .record')].flatMap(record=>{
        const title=record.querySelector('h2 a'), date=record.querySelector('.record-meta time'), desc=record.querySelector('.result'), pdf=record.querySelector('.record-actions a[href$=".pdf"]');
        if(!title||!date||!desc||!pdf||!record.id) return [];
        const href=safeLink(title.getAttribute('href')), pdfHref=safeLink(pdf.getAttribute('href')), evidence=safeLink('papers.html#'+encodeURIComponent(record.id));
        if(!href||!pdfHref||!evidence) return [];
        return [{title:title.textContent.trim(),href,date:date.textContent.trim(),published:date.dateTime,description:desc.textContent.trim(),kind:'Research',pdf:pdfHref,evidence,evidenceLabel:'Catalogue'}];
      });
      const map=new Map(paperPool.map(p=>[p.title,p]));
      additional.forEach(p=>{if(!map.has(p.title)) map.set(p.title,p)});
      paperPool=[...map.values()];paperBag=[];
      if(!reading(selected)) showPapers();
    }catch { /* The hand-selected cards remain if the catalogue is unavailable. */ }
  }
  function reading(section) {
    if(document.hidden||section.matches(':hover')||section.contains(document.activeElement)||Date.now()<(touchUntil.get(section)||0)) return true;
    const selection=window.getSelection();
    return !!selection&&!selection.isCollapsed&&section.contains(selection.anchorNode);
  }
  function nextStory() {
    if(!storyBag.length) storyBag=randomOrder(articles.map((_,i)=>i));
    const at=storyBag.findIndex(i=>i!==current);
    return at<0?(storyBag.pop(),(current+1)%articles.length):storyBag.splice(at,1)[0];
  }
  for(const section of [selected,findings]){
    for(const event of ['pointerdown','focusin','focusout','pointerleave'])section.addEventListener(event,()=>touchUntil.set(section,Date.now()+18000),{passive:true});
  }
  let paperTick=0, storyTick=0;
  function rotate(now) {
    if(reduced.matches||document.hidden)return;
    if(inside.has(selected)&&!reading(selected)&&now-paperTick>=24000){paperTick=now; if(paperPool.length>cards.length)showPapers()}
    if(inside.has(findings)&&!reading(findings)&&now-storyTick>=20000){storyTick=now; if(articles.length>1)select(nextStory())}
  }

  // Random opening finding, avoiding the previous visit when possible.
  try {
    const key = 'plenum-research-last-finding';
    const last = localStorage.getItem(key);
    const available=articles.map((_,i)=>i).filter(i=>articles[i].dataset.finding!==last);current=available[Math.floor(Math.random()*available.length)]??0;
    localStorage.setItem(key, articles[current].dataset.finding);
  } catch { /* No storage is required to use the controls. */ }

  // Custom properties can contain light-dark(), which needs a resolved color on canvas.
  function readColors() {
    const style = getComputedStyle(selected.querySelector('.selected-papers'));
    const probe = document.createElement('span');
    selected.querySelector('.selected-papers').append(probe);
    colors = {};
    for (const name of ['paper','ink','muted','ice','violet','amber']) {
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
        ctx.shadowBlur = 10;
        point(ctx,x,y,Math.max(3,radius*.032),colors.amber);
        ctx.strokeStyle = colors.amber;
        ctx.beginPath();
        ctx.arc(x,y,Math.max(7,radius*.073),0,tau);
        ctx.stroke();
      } else {
        const fade = j<354 ? 1 : clamp((354+255*morph-j)/10);
        if (!fade) continue;
        const r = Math.max(.95,radius*(.029-.005*morph))*(.93+.07*Math.cos(distance*9));
        point(ctx,x,y,r,j%8===1 ? colors.ink:colors.ice,fade*(.73+.2*Math.sin(9*distance)+.07*Math.cos(4*a)));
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

  const images = {samples,branches,cube};
  const diagrams = {simplex,bias};
  function paint(canvas) {
    if (!sizes.has(canvas)) return;
    const {ctx,w,h} = sizes.get(canvas);
    ctx.clearRect(0,0,w,h);
    ctx.save();
    const image = canvas.parentElement.dataset.illustration;
    const seconds = playback ?? 4;
    if (image) {
      center(ctx,w,h,330,182);
      images[image](ctx,elapsed);
    } else if (canvas.hasAttribute('data-population')) {
      words(ctx,w,h,Number(canvas.dataset.population),seconds);
    } else {
      diagrams[canvas.dataset.diagram](ctx,w,h,seconds);
    }
    ctx.restore();
  }
  function fit(canvas) {
    const {width:w,height:h} = canvas.getBoundingClientRect();
    if (!w || !h) return;
    const ratio = Math.min(devicePixelRatio || 1,2);
    canvas.width = Math.round(w*ratio);
    canvas.height = Math.round(h*ratio);
    const ctx = canvas.getContext('2d');
    ctx.scale(ratio,ratio);
    sizes.set(canvas,{ctx,w,h});
    paint(canvas);
  }
  function showBits(n) {
    bits = n;
    findings.querySelectorAll('[data-bits]').forEach(button=>{
      button.setAttribute('aria-pressed',String(Number(button.dataset.bits)===bits));
    });
    findings.querySelectorAll('.count-field strong').forEach((node,i)=>{
      node.textContent = bits===10 ? '354' : String(608+i);
      node.classList.toggle('extra',bits===11 && i===1);
    });
  }
  function playingArt() {
    return !reduced.matches && art.some(canvas=>inside.has(canvas));
  }
  function tick(now) {
    frameId = null;
    if (document.hidden) return;
    const showArt = playingArt();
    const story = articles[current];
    const playStory = playback!==null && inside.has(story);
    if (!showArt && !playStory) {
      lastFrame = 0;
      return;
    }
    frameId = requestAnimationFrame(tick);
    if (now-lastFrame<33) return;
    const dt = lastFrame ? Math.min((now-lastFrame)/1000,.08):0;
    lastFrame = now;
    if (showArt) {
      elapsed += dt;
      for (const canvas of art) if (inside.has(canvas)) paint(canvas);
    }
    if (playStory) {
      playback += dt;
      if (story.dataset.finding==='words' && bits===10 && playback>=1.6) showBits(11);
      if (playback>=3) playback = null;
      story.querySelectorAll('canvas').forEach(paint);
    }
  }
  function wake() {
    if (!document.hidden && frameId==null) frameId = requestAnimationFrame(tick);
  }
  function select(index) {
    current = index;
    articles.forEach((article,i)=>{article.hidden = i!==index});
    const story = articles[index];
    story.querySelector('.brief-controls').hidden = false;
    playback = reduced.matches ? null:0;
    if (story.dataset.finding==='words') showBits(playback===null ? 11:10);
    story.querySelectorAll('canvas').forEach(fit);
    wake();
  }

  readColors();
  selected.classList.add('is-ready');
  findings.classList.add('is-ready');
  findings.querySelector('.brief-stories').classList.add('is-active');
  if(next) next.hidden = true;
  findings.addEventListener('click',event=>{
    const button = event.target.closest('button');
    if (!button || button===next) return;
    const story = articles[current];
    if (button.hasAttribute('data-bits')) {
      playback = null;
      showBits(Number(button.dataset.bits));
    } else if (button.hasAttribute('data-replay')) {
      playback = 0;
      if (story.dataset.finding==='words') showBits(10);
      wake();
    }
    story.querySelectorAll('canvas').forEach(paint);
  });
  const resize = new ResizeObserver(entries=>entries.forEach(({target})=>fit(target)));
  const visibility = new IntersectionObserver(entries=>{
    for (const {target,isIntersecting} of entries) {
      if (isIntersecting) inside.add(target);
      else inside.delete(target);
    }
    wake();
  });
  for (const elem of [...art,...articles,selected,findings]) visibility.observe(elem);
  for (const canvas of [...art,...findings.querySelectorAll('canvas')]) resize.observe(canvas);
  new MutationObserver(()=>{
    readColors();
    sizes.forEach((_,canvas)=>paint(canvas));
  }).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
  reduced.addEventListener('change',()=>{
    if (reduced.matches && playback!==null) {
      playback = null;
      if (articles[current].dataset.finding==='words') showBits(11);
      articles[current].querySelectorAll('canvas').forEach(paint);
    }
    wake();
  });
  document.addEventListener('visibilitychange',()=>{
    if (document.hidden) {
      cancelAnimationFrame(frameId);
      frameId = null;
      lastFrame = 0;
    } else wake();
  });
  select(current);
  loadPapers();
  paperTick=storyTick=performance.now();
  setInterval(()=>rotate(performance.now()),1000);
})();
