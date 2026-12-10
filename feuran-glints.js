// Sample the typeset letters once per resize so the glints catch the strokes
// even when a device substitutes a font or the heading changes size.
const title = document.querySelector('.feuran-name');
const layer = document.createElement('canvas');
layer.setAttribute('aria-hidden', 'true');
const ink = layer.getContext('2d', {willReadFrequently:true});
const staticView = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
const light = () => document.documentElement.dataset.theme === 'light';
let points = [], bright = [], frame, last = 0, visible = true, unit, wave;

function setType() {
  if (!title.isConnected || document.documentElement.hasAttribute('data-flight')) return;
  const style = getComputedStyle(title);
  const box = title.getBoundingClientRect();
  const em = parseFloat(style.fontSize);
  const ratio = Math.min(3, Math.max(2, devicePixelRatio));
  unit = Math.max(0.7, em / 70);
  const pad = .42 * em;
  const w = layer.width = Math.ceil((box.width + 2*pad)*ratio);
  const h = layer.height = Math.ceil((box.height + 2*pad)*ratio);
  ink.scale(ratio, ratio);
  ink.font = style.fontWeight + ' ' + style.fontSize + ' ' + style.fontFamily;
  const glyph = ink.measureText('F');
  const baseline = pad + (box.height + (glyph.fontBoundingBoxAscent ?? em*.9) - (glyph.fontBoundingBoxDescent ?? em*.22))/2;
  const text = title.firstChild;
  const range = document.createRange();
  for (let i=0; i<text.length; i++) {
    range.setStart(text, i);
    range.setEnd(text, i+1);
    const offset = range.getBoundingClientRect().left - box.left;
    ink.fillText(text.data[i], pad + offset, baseline);
  }
  const mask = ink.getImageData(0,0,w,h).data;
  const hit = (x,y) => mask[4*(y*w+x)+3] > 150;
  // Project the points onto the same 108Ã‚Â° gradient as the text.
  const tilt = Math.tan(Math.PI/10);
  const period = box.width * 1.5;
  const sweep = period + box.height * tilt;
  const edges = [], inside = [];
  for (let y=1; y<h-1; y+=2) for (let x=1; x<w-1; x+=2) {
    if (!hit(x,y)) continue;
    const p = {x:x/ratio, y:y/ratio};
    p.u = (p.x - pad) / period;
    p.v = (p.y - pad) * tilt / sweep;
    p.span = period / sweep;
    inside.push(p);
    if (!hit(x-2,y) || !hit(x+2,y) || !hit(x,y-2) || !hit(x,y+2)) edges.push(p);
  }
  ink.clearRect(0,0,w,h);
  points = [];
  bright = [];
  if (!edges.length) return;
  let seed = 1701;
  const random = () => (seed = seed*16807 % 2147483647) / 2147483647;
  for (let i=0; i<220; i++) {
    const p = inside[Math.floor(random()*inside.length)];
    points.push({...p, phase:random()*6.28, speed:1.25+random()*1.4, r:.38+random()*.72});
  }
  // Stagger the highlights across the word, alternating large and fine glints.
  for (const k of [0,4,2,5,1,3,5,0,3,1,4,2]) {
    const bin = edges.filter(p => Math.floor(6*(p.x-pad)/box.width) === k);
    if (bin.length) bright.push(bin[Math.floor(random()*bin.length)]);
  }
  draw(0);
}

function shine(p, strength, size, day, gold) {
  const reach = size*unit*(.55+.45*strength);
  ink.save();
  ink.translate(p.x, p.y);
  ink.globalAlpha = strength;
  const bloom = ink.createRadialGradient(0,0,0,0,0,reach);
  const tint = gold ? '255,196,108' : '145,205,255';
  bloom.addColorStop(0,'#fff');
  bloom.addColorStop(.12,'rgba('+tint+',.91)');
  bloom.addColorStop(.40,'rgba('+tint+',.26)');
  bloom.addColorStop(1,'rgba('+tint+',0)');
  ink.fillStyle = bloom;
  ink.fillRect(-reach,-reach,2*reach,2*reach);
  ink.fillStyle = day ? (gold ? '#ffedc4' : '#e3f5ff') : '#fff';
  ink.rotate(.16*Math.cos(p.x));
  ink.beginPath();
  for (let i=0;i<4;i++) {
    const length = reach*(i%2 ? 1.12 : .88);
    ink.moveTo(-2.4*unit,0);
    ink.quadraticCurveTo(-.42*unit,-2.8*unit,0,-length);
    ink.quadraticCurveTo(.42*unit,-2.8*unit,2.4*unit,0);
    ink.rotate(Math.PI/2);
  }
  ink.fill();
  // Thin diffraction spikes project past the silhouette on a bright catch.
  for (let j=0; j<2; j++) {
    const r = reach*(j ? .85 : 1.16);
    const streak = ink.createLinearGradient(-r,0,r,0);
    streak.addColorStop(0,'rgba('+tint+',0)');
    streak.addColorStop(.38,'rgba('+tint+',.96)');
    streak.addColorStop(.5,'#fff');
    streak.addColorStop(.62,'rgba('+tint+',.96)');
    streak.addColorStop(1,'rgba('+tint+',0)');
    ink.fillStyle = streak;
    ink.fillRect(-r,-.55,2*r,1.1);
    ink.rotate(Math.PI/2);
  }
  ink.restore();
}

function draw(t) {
  ink.clearRect(0,0,layer.width,layer.height);
  const day = light();
  if (!wave || wave.playState === 'idle') {
    wave = title.getAnimations().find(a => a.animationName === 'feuran-wave');
  }
  const phase = wave?.effect.getComputedTiming().progress ?? 0;
  const warm = p => Math.abs(((p.u - phase + 1) % 1)*p.span + p.v - .5) < .165;
  for (const p of points) {
    const sparkle = (.5+.5*Math.sin(t*p.speed+p.phase))**9;
    if (sparkle<.045) continue;
    ink.globalAlpha = sparkle*(day ? .65 : .95);
    ink.fillStyle = day ? (warm(p) ? '#ffdb93' : '#a4daff') : '#fff';
    ink.beginPath();
    ink.arc(p.x,p.y,p.r*unit,0,Math.PI*2);
    ink.fill();
  }
  ink.globalAlpha = 1;
  const span = bright.length*.61;
  bright.forEach((p,i)=>{
    const age = (t+.59+span-.61*i)%span;
    if (age<1.68) shine(p,Math.sin(Math.PI*age/1.68)**2.6,i%2 ? 14 : 20,day,warm(p));
  });
}

function animate(now) {
  if (now-last>=1000/32) {
    draw(now/1000);
    last = now;
  }
  frame = requestAnimationFrame(animate);
}

function sync() {
  cancelAnimationFrame(frame);
  if (staticView.matches || document.hidden || !visible) return;
  frame = requestAnimationFrame(animate);
}

if (ink) {
  title.append(layer);
  document.addEventListener('feuran-settled',setType);
  new ResizeObserver(setType).observe(title);
  new IntersectionObserver(([entry])=>{visible=entry.isIntersecting;sync();}).observe(title);
  document.fonts.ready.then(setType);
  staticView.addEventListener('change',sync);
  document.addEventListener('visibilitychange',sync);
}
