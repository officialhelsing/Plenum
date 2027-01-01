import { forms } from './forms.mjs';
const figure = document.querySelector('.math-form');
let canvas = figure.querySelector('canvas');
const still = document.createElement('img');
still.className = 'form-still';
still.alt = '';
still.width = 1080;
still.height = 900;
canvas.before(still);
const home = figure.matches('a');
const typeStudy = home && figure.hasAttribute('data-character-study');
if (typeStudy) {
  const plate=document.createElement('canvas');
  plate.className='form-still printed';
  plate.setAttribute('aria-hidden','true');
  canvas.before(plate);
  import('./character-screen.js').then(({screen})=>{
    const print=screen(plate);
    function poster(){
      if(!still.complete||!still.naturalWidth||!canvas.hidden)return;
      print(still,figure.clientWidth,figure.clientHeight,devicePixelRatio||1,document.documentElement.dataset.theme==='light');
      plate.classList.add('ready');
    }
    still.addEventListener('load',poster);
    new ResizeObserver(poster).observe(figure);
    new MutationObserver(poster).observe(canvas,{attributes:true,attributeFilter:['hidden']});
    poster();
  });
}
const motion = matchMedia('(prefers-reduced-motion:no-preference) and (forced-colors:none)');
const play = document.querySelector('.form-play');
let paused = false;
function reflectMotion(){
  if (!play) return;
  play.hidden = !motion.matches;
  play.title = paused ? 'Resume motion' : 'Pause motion';
  play.classList.toggle('paused', paused);
  play.setAttribute('aria-label', play.title);
}
reflectMotion();
play?.addEventListener('click', () => {
  paused = !paused;
  reflectMotion();
  sync();
});
const period = 48000;
const requested=forms.findIndex(f=>f.id===(home?document.documentElement.dataset.initialForm:figure.dataset.form));
let current=Math.max(0,requested);

const wireKinds=new Set([1,7,8,9]);
const lean = {x: 0, y: 0};
const target = {x: 0, y: 0};
figure.addEventListener('pointermove', event => {
  if (home || !motion.matches || event.pointerType !== 'mouse' || gesture) return;
  const box = figure.getBoundingClientRect();
  target.x = .30 * ((event.clientX - box.left) / box.width - .5);
  target.y = .24 * ((event.clientY - box.top) / box.height - .5);
});
figure.addEventListener('pointerleave', event => {
  if(event.pointerType==='mouse'&&!gesture)target.x=target.y=0;
});
// The landing illustration remains scrollable and tappable. Direct camera rotation belongs to form studies.
let gesture=null, suppressClickUntil=0;
const dragPointer=event=>event.pointerType==='mouse'||event.pointerType==='touch'||event.pointerType==='pen';
const clamp=(v,limit)=>Math.max(-limit,Math.min(limit,v));
function syncTouchAction(){
  const active=!home&&motion.matches&&!canvas.hidden&&!!draw;
  figure.draggable=false;
  if(active){
    figure.style.touchAction='none';
    figure.style.cursor=gesture?'grabbing':'grab';
  }else{
    figure.style.removeProperty('touch-action');
    figure.style.removeProperty('cursor');
  }
}
{
  figure.addEventListener('pointerdown',event=>{
    suppressClickUntil=0;
    if(home||!dragPointer(event)||!event.isPrimary||event.button!==0||!motion.matches||canvas.hidden||!draw||gesture)return;
    const box=figure.getBoundingClientRect();
    if(!box.width||!box.height)return;
    gesture={id:event.pointerId,x:event.clientX,y:event.clientY,w:box.width,h:box.height,
      baseX:lean.x,baseY:lean.y,moved:false};
    syncTouchAction();
    try{figure.setPointerCapture(event.pointerId)}catch{}
  });
  figure.addEventListener('pointermove',event=>{
    if(!gesture||event.pointerId!==gesture.id)return;
    const dx=event.clientX-gesture.x,dy=event.clientY-gesture.y;
    if(!gesture.moved&&Math.hypot(dx,dy)<7)return;
    gesture.moved=true;
    pressed=false;
    target.x=clamp(gesture.baseX+2.4*dx/gesture.w,Math.PI);
    target.y=clamp(gesture.baseY+2.4*dy/gesture.h,Math.PI/2);
    if(paused){lean.x=target.x;lean.y=target.y;paint();}
  });
  const endGesture=event=>{
    if(!gesture||event.pointerId!==gesture.id)return;
    if(gesture.moved)suppressClickUntil=performance.now()+800;
    gesture=null;
    pressed=false;
    syncTouchAction();
  };
  for(const name of ['pointerup','pointercancel','lostpointercapture'])
    figure.addEventListener(name,endGesture);
  figure.addEventListener('dragstart',event=>{if(motion.matches&&!canvas.hidden&&draw)event.preventDefault();});
  window.addEventListener('blur',()=>{gesture=null;pressed=false;suppressClickUntil=0;syncTouchAction();});
  // Window capture runs before the site's document-level transition listener.
  window.addEventListener('click',event=>{
    if(event.detail!==0&&suppressClickUntil>performance.now()&&figure.contains(event.target)){
      event.preventDefault();
      event.stopImmediatePropagation();
      suppressClickUntil=0;
    }
  },true);
}

// Fisher–Yates without replacement. Separate wireframes with at least one
// surface so that each wire network can unfold into a continuous sheet.
const hold=10000, change=6000, step=hold+change;
function shuffle(first,previous=-1) {
  const pool=forms.map((_,i)=>i).filter(i=>i!==first);
  const incompatible=(a,b)=>a===b||(wireKinds.has(a)&&wireKinds.has(b));
  let order;
  do{
    for(let i=pool.length-1;i>0;--i){
      const j=Math.floor(Math.random()*(i+1));
      [pool[i],pool[j]]=[pool[j],pool[i]];
    }
    order=first>=0?[first,...pool]:pool.slice();
  }while(order.some((v,i)=>incompatible(i?order[i-1]:previous,v)));
  return order;
}
const weights=new Float32Array(3),angles=new Float32Array(3);
const bodies=new Int32Array(2),times=new Float32Array(2);
// Initial camera angles keep the folds and edge networks legible on first paint.
const offsets=[3.28,0,0,2.87,.81,1.58,2.29,0,.08,4.73,2.86,5.43,1.45,2.52,.29];
let order=home?shuffle(requested):[current], upcoming=[], pressed=false, focused=false;
let graph=1,progress=0;
function select(index) {
  current=index;
  const {id,name}=forms[current];
  figure.dataset.form=id;
  if(home) {
    figure.href=id+'.html';
    figure.setAttribute('aria-label','Learn about '+name);
  }
  updateStill();
}
function updateStill(){
  const scheme=document.documentElement.dataset.theme==='light'?'light':'dark';
  const url='forms/'+forms[current].id+'-'+scheme+'.webp';
  if(still.getAttribute('src')!==url)still.src=url;
}
function pose(t){
  const a=order[0];
  if(home&&order.length===1&&!upcoming.length)upcoming=shuffle(-1,a);
  const b=home?(order[1]??upcoming[0]):a;
  const x=home?Math.max(0,Math.min(1,(t-hold)/change)):0;
  const blend=x*x*x*(10+x*(6*x-15));
  const ta=offsets[a]+t*2*Math.PI/period;
  const tb=offsets[b]+(t-step)*2*Math.PI/period;
  const fromWire=wireKinds.has(a),toWire=wireKinds.has(b);
  const material=i=>i===0?0:wireKinds.has(i)?1:2;
  // Landing page: render exactly one shape into the ASCII layer.
  // Fade around the switch, rather than blending two different bodies.
  if(typeStudy){
    const chosen=x<.5?a:b,time=x<.5?ta:tb,m=material(chosen);
    weights.fill(0);angles.fill(0);weights[m]=1;angles[m]=time;
    graph=chosen;bodies[0]=bodies[1]=chosen;times[0]=times[1]=time;progress=0;
    if(current!==chosen)select(chosen);
    const fade=Math.min(1,Math.abs(x-.5)*7);
    canvas.style.opacity=String(fade*fade*(3-2*fade));
    return;
  }
  weights.fill(0);
  angles.fill(0);
  weights[material(a)]+=1-blend;
  weights[material(b)]+=blend;
  angles[material(a)]=ta;
  if(material(a)===material(b))angles[material(a)]=ta+(tb-ta)*blend;
  else angles[material(b)]=tb;
  if(fromWire||toWire)graph=fromWire?a:b;
  bodies[0]=fromWire?b:a;
  bodies[1]=toWire?a:b;
  times[0]=fromWire?tb:ta;
  times[1]=toWire?ta:tb;
  progress=fromWire||toWire?0:blend;
  const dominant=x<.5?a:b;
  if(current!==dominant)select(dominant);
}
select(order[0]);
if(home){
  function stepForm(by) {
    order=shuffle((current+by+forms.length)%forms.length);
    upcoming=[];
    elapsed=0;
    sync();
  }
  // Keep the destination stable between tabbing to the artwork and Enter.
  figure.addEventListener('focus',()=>{focused=figure.matches(':focus-visible');});
  figure.addEventListener('blur',()=>{focused=false;});
  figure.addEventListener('pointerdown',()=>{pressed=true;});
  const release=()=>{pressed=false;};
  for(const event of ['pointerup','pointercancel','blur'])window.addEventListener(event,release);
  figure.addEventListener('keydown',event=>{
    if(event.key!=='ArrowLeft'&&event.key!=='ArrowRight')return;
    event.preventDefault();
    focused=true;
    stepForm(event.key==='ArrowRight'?1:-1);
  });
}

let draw = null, visible = false, elapsed = 0, previous = null, handle = 0;
function paint() {
  pose(elapsed);
  if (draw && visible && !document.hidden && !document.documentElement.hasAttribute('data-traverse') && !document.documentElement.hasAttribute('data-research-scrolling')) draw();
}
function frame(now) {
  if (previous === null) previous = now;
  if (now - previous >= 1000/(typeStudy?30:60) - 1) {
    const dt = Math.min(now - previous, 65);
    const ease = 1 - Math.exp(-dt / 250);
    lean.x += (target.x - lean.x) * ease;
    lean.y += (target.y - lean.y) * ease;
    if(!pressed&&!focused){
      elapsed+=dt;
      if(home&&elapsed>=step){
        elapsed-=step;
        order.shift();
        if(!order.length){order=upcoming;upcoming=[];}
      }else if(!home)elapsed%=period;
    }
    previous = now;
    paint();
  }
  handle = requestAnimationFrame(frame);
}
// A context-free browser still gets the full shuffled collection.
let stillTimer;
function nextStill(){
  if(pressed||focused){stillTimer=setTimeout(nextStill,400);return;}
  order.shift();
  if(!order.length){order=upcoming;upcoming=[];}
  elapsed=0;
  sync();
}
function sync() {
  cancelAnimationFrame(handle);
  previous = null;
  paint();
  clearTimeout(stillTimer);
  if(paused||!visible||!motion.matches||document.hidden||document.documentElement.hasAttribute('data-traverse')||document.documentElement.hasAttribute('data-research-scrolling'))return;
  if(draw)handle=requestAnimationFrame(frame);
  else if(home)stillTimer=setTimeout(nextStill,step);
}

function updateMotion() {
  reflectMotion();
  if (!motion.matches) {
    gesture=null;pressed=false;suppressClickUntil=0;
    order=home?shuffle(current):[current];upcoming=[];
    elapsed = 0;
    lean.x = lean.y = target.x = target.y = 0;
  }
  syncTouchAction();
  sync();
}

let starting = false, worker, busy = false, dirty = false;
let size;
function measure() {
  size = { w:figure.clientWidth, h:figure.clientHeight, density:devicePixelRatio || 1 };
}
measure();
function scene() {
  return { ...size, graph, bodies, times, progress, angles, weights, lean,
    day:document.documentElement.dataset.theme === 'light' ? 1 : 0 };
}
function send() {
  if (busy) { dirty = true; return; }
  busy = true;
  worker.postMessage(scene());
}
function show() {
  if (!canvas.hidden) return;
  canvas.hidden = false;
  syncTouchAction();
  if (motion.matches) canvas.animate([{opacity:0},{opacity:1}], {duration:230,easing:'ease-out'});
}
async function localRenderer() {
  try {
    const {renderer} = typeStudy ? await import('./character-form.js') : await import('./form-engine.js?v=1');
    const render = await renderer(canvas);
    if (!render) return;
    draw = () => { render(scene()); show(); };
    sync();
  } catch { /* The linked poster and keyboard controls remain available. */ }
}
function localFallback() {
  if (worker) {
    worker.terminate();
    worker = null;
    const replacement = canvas.cloneNode(false);
    canvas.replaceWith(replacement);
    canvas = replacement;
    canvas.hidden = true;
  }
  draw = null;
  syncTouchAction();
  canvas.addEventListener('webglcontextlost', event => {
    event.preventDefault();
    draw = null;
    canvas.hidden = true;
    syncTouchAction();
    sync();
  });
  canvas.addEventListener('webglcontextrestored', localRenderer);
  localRenderer();
}
function start() {
  if (starting || worker || draw || !motion.matches || document.hidden || !visible ||
      document.documentElement.hasAttribute('data-traverse')) return;
  starting = true;
  if (!canvas.transferControlToOffscreen || !window.Worker) return localFallback();
  try {
    worker = new Worker(new URL(typeStudy?'./character-form.js':'./form-engine.js?v=1', import.meta.url), {type:'module'});
    worker.onerror = localFallback;
    worker.onmessage = ({data}) => {
      if (data === 'painted') {
        busy = false;
        show();
        if (dirty) { dirty = false; paint(); }
      } else if (data === 'ready') {
        busy = false;
        draw = send;
        sync();
      } else if (data === 'fallback') {
        localFallback();
      } else if (data === 'still') {
        draw = null;
        canvas.hidden = true;
        syncTouchAction();
        sync();
      }
    };
    const offscreen = canvas.transferControlToOffscreen();
    worker.postMessage({canvas:offscreen}, [offscreen]);
  } catch { localFallback(); }
}
function resize() { measure(); paint(); }
if ('ResizeObserver' in window) new ResizeObserver(resize).observe(figure);
else window.addEventListener('resize', resize);
new MutationObserver(()=>{updateStill();paint();}).observe(document.documentElement, {attributes:true, attributeFilter:['data-theme']});
if ('IntersectionObserver' in window) {
  new IntersectionObserver(([entry]) => {
    visible = entry.isIntersecting;
    if (visible) start();
    sync();
  }).observe(figure);
} else visible = true;
motion.addEventListener('change', () => { updateMotion(); start(); });
document.addEventListener('visibilitychange', () => { start(); sync(); });
document.addEventListener('plenum-settled', () => { start(); sync(); });
document.addEventListener('research-scroll-state',()=>{if(!document.documentElement.hasAttribute('data-research-scrolling'))start();sync()});
window.addEventListener('pageshow', event => { if (event.persisted) { start(); sync(); } });
requestAnimationFrame(start);
sync();
