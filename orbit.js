import { ringGeometry } from './orbit-shape.mjs';

const figure = document.querySelector('.orbit');
const circles = [...figure.querySelectorAll('circle')];
const control = figure.querySelector('button');
const motion = matchMedia('(prefers-reduced-motion: no-preference)');
const period = 24000;
let visible = false;
let paused = false;
let elapsed = 0;
let last = null;
let frame = 0;

function draw() {
  const rings = ringGeometry((elapsed % period) / period * Math.PI * 2);
  for (const [i, circle] of circles.entries()) {
    circle.setAttribute('transform', rings[i].transform);
    circle.setAttribute('opacity', rings[i].opacity);
  }
}

function animate(now) {
  if (last === null) last = now;
  if (now - last >= 1000/30) {
    elapsed += now - last;
    last = now;
    draw();
  }
  frame = requestAnimationFrame(animate);
}

function sync() {
  cancelAnimationFrame(frame);
  last = null;
  control.hidden = !motion.matches;
  if (!motion.matches) { elapsed = 0; draw(); }
  if (motion.matches && visible && !paused && !document.hidden) frame = requestAnimationFrame(animate);
}

control.addEventListener('click', () => {
  paused = !paused;
  control.setAttribute('aria-label', paused ? 'Play animation' : 'Pause animation');
  control.dataset.paused = String(paused);
  sync();
});
new IntersectionObserver(([entry]) => { visible = entry.isIntersecting; sync(); }).observe(figure);
motion.addEventListener('change', sync);
document.addEventListener('visibilitychange', sync);
sync();
