(() => {
  const menu = document.querySelector('.contents details');
  const summary = menu.querySelector('summary');
  const name = summary.querySelector('.chapter-name');
  const links = Array.from(menu.querySelectorAll('a'));
  const chapters = links.map(a => document.getElementById(a.hash.slice(1)));
  const compact = matchMedia('(max-width:39rem)');
  const adapt = () => { menu.open = !compact.matches; };
  adapt();
  compact.addEventListener('change', adapt);

  function dismiss(event) {
    if (compact.matches && menu.open && !menu.contains(event.target)) menu.open = false;
  }
  document.addEventListener('click', dismiss);
  document.addEventListener('focusin', dismiss);
  menu.addEventListener('click', event => {
    if (compact.matches && event.target.closest('a')) menu.open = false;
  });
  menu.addEventListener('keydown', event => {
    if (event.key === 'Escape' && compact.matches && menu.open) {
      menu.open = false;
      summary.focus({preventScroll:true});
    }
  });

  let current = -1;
  let pending = false;
  function markSection() {
    pending = false;
    if (compact.matches && menu.open) return;
    const line = Math.max(90, innerHeight * .27);
    const atEnd = scrollY + innerHeight >= document.documentElement.scrollHeight - 2;
    let next;
    if (atEnd) {
      // Several final sections can share the same scroll position on tall screens.
      const target = links.findIndex(link => link.hash === location.hash);
      next = target >= 0 && chapters[target].getBoundingClientRect().top >= menu.offsetHeight - 1
        ? target : links.length - 1;
    } else {
      next = chapters.findLastIndex(el => el.getBoundingClientRect().top <= line);
    }
    if (current === next) return;
    if (current >= 0) links[current].removeAttribute('aria-current');
    if (next >= 0) links[next].setAttribute('aria-current','location');
    name.textContent = next >= 0 ? links[next].textContent : '';
    current = next;
  }
  function updateSection() {
    if (!pending) requestAnimationFrame(markSection);
    pending = true;
  }
  menu.addEventListener('toggle', () => {
    if (compact.matches && menu.open && menu.getBoundingClientRect().bottom > innerHeight) {
      menu.scrollIntoView({block:'nearest',behavior:'instant'});
    }
    updateSection();
  });
  window.addEventListener('scroll', updateSection, {passive:true});
  window.addEventListener('resize', updateSection);
  window.addEventListener('pageshow', updateSection);
  window.addEventListener('hashchange', updateSection);
  updateSection();
})();

(() => {
  const slider = document.querySelector('#threshold');
  const chart = document.querySelector('.gap-chart');
  function compare() {
    const j = slider.valueAsNumber;
    const power = (1 + 1 / j).toFixed(5).replace(/(\.\d{3}\d?)0$/, '$1').replace(/(\.\d{3})0$/, '$1');
    chart.style.setProperty('--x', (j - 50) / 2 + '%');
    chart.style.setProperty('--y', (100 - 5000 / j) + '%');
    document.querySelector('#j-value').textContent = 'J = ' + j;
    document.querySelector('#power').textContent = power;
    document.querySelector('#explanation').textContent = j < 100
      ? 'The candidate would beat the target at this value of J. Even all the integers below 100 would give us only a finite range.'
      : j === 100
      ? 'The powers match at J = 100. Dividing by the logarithmic factor leaves the bound too small to rule out the target time.'
      : 'The candidate falls below the target. We need a lower bound that still beats the clock for arbitrarily large fixed values of J.';
  }
  slider.addEventListener('input', compare);
  window.addEventListener('pageshow', compare);
  compare();

  // Ten binary choices give 1,024 leaves. The lit route is one root-to-leaf path.
  const canvas = document.querySelector('#search-tree');
  const tree = canvas.closest('button');
  let ctx;
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const root = document.documentElement;
  const tau = Math.PI * 2;
  const depth = 10;
  const leaves = 2 ** depth;
  const layers = Array.from({length:depth+1}, (_, d) =>
    Array.from({length:2**d}, (_, i) => ({
      angle: tau * (i + .5) / 2**d,
      radius: d / depth, x:0, y:0, z:0
    })));
  let active = false, frame, last = 0, time = 0, path = 131;
  function draw(t) {
    if (!ctx) return;
    const w = canvas.width, h = canvas.height;
    const unit = Math.min(w, h) / 610;
    const light = root.dataset.theme === 'light';
    const ink = light ? '19,42,55' : '216,232,241';
    const blue = light ? '16,102,150' : '139,216,255';
    ctx.setTransform(unit,0,0,unit,w/2,h/2);
    ctx.clearRect(-w/unit/2,-h/unit/2,w/unit,h/unit);
    const phase = t * .075;
    const glow = ctx.createRadialGradient(0,0,0,0,0,300);
    glow.addColorStop(0,'rgba(' + blue + ',.045)');
    glow.addColorStop(.74,'rgba(' + blue + ',.026)');
    glow.addColorStop(1,'rgba(' + blue + ',0)');
    ctx.fillStyle = glow;
    ctx.fillRect(-310,-310,620,620);
    const tilt = .54 + .15 * Math.sin(phase * 1.7);
    const rot = -.48 + .09 * Math.sin(phase * 1.3);
    for (const row of layers) for (const p of row) {
      const u = p.radius, a = p.angle + phase;
      const theta = a + 1.55 * (1-u) + .16 * Math.sin(3*a + phase) * u;
      const r = 253 * Math.pow(u,.94) * (1 + .032 * Math.cos(3*a-2*phase));
      const x = r * Math.cos(theta), y = r * Math.sin(theta);
      const z = r * (.33 * Math.sin(theta*2+u*2.8+phase) + .12 * Math.sin(3*a-u*4));
      const Y = y*Math.cos(tilt) - z*Math.sin(tilt);
      p.z = (z*Math.cos(tilt) + y*Math.sin(tilt))/290;
      p.x = (x*Math.cos(rot) - Y*Math.sin(rot)) * (1 + .095*p.z);
      p.y = (x*Math.sin(rot) + Y*Math.cos(rot)) * (1 + .095*p.z);
    }
    function branch(a,b) {
      const dx=b.x-a.x,dy=b.y-a.y;
      ctx.moveTo(a.x,a.y);
      ctx.bezierCurveTo(a.x+.42*dx-.19*dy,a.y+.42*dy+.19*dx,
                        a.x+.66*dx-.16*dy,a.y+.66*dy+.16*dx,b.x,b.y);
    }
    ctx.lineCap='round';
    for (let d=1;d<=depth;d++) {
      const row=layers[d];
      ctx.lineWidth=1.3-.072*d;
      for (let bin=0;bin<4;bin++) {
        ctx.beginPath();
        for (let i=0;i<row.length;i++) {
          const b=row[i];
          if (Math.max(0,Math.min(3,Math.floor((b.z+1)*2)))!==bin) continue;
          branch(layers[d-1][i>>1],b);
        }
        ctx.strokeStyle='rgba('+ink+','+(.22+bin*.135)+')';
        ctx.stroke();
      }
      ctx.fillStyle='rgba('+ink+','+(d===depth?.76:.62)+')';
      ctx.beginPath();
      for (const b of row) {
        const size=(d===depth?.92:1.9-d*.11)*(1+.4*b.z);
        ctx.moveTo(b.x+size,b.y);ctx.arc(b.x,b.y,size,0,tau);
      }
      ctx.fill();
    }
    ctx.save();
    ctx.strokeStyle='rgb('+blue+')';ctx.lineWidth=1.75;ctx.shadowColor=ctx.strokeStyle;ctx.shadowBlur=8*unit;
    ctx.beginPath();
    for(let d=1;d<=depth;d++) {
      const i=path>>(depth-d);
      branch(layers[d-1][i>>1],layers[d][i]);
    }
    ctx.stroke();
    for(let d=0;d<=depth;d++){
      const p=layers[d][path>>(depth-d)];
      ctx.fillStyle='rgb('+blue+')';ctx.beginPath();ctx.arc(p.x,p.y,d===0||d===depth?3.5:2.1,0,tau);ctx.fill();
    }
    ctx.restore();
  }
  function tick(now) {
    if (now-last>=1000/30) {
      time+=Math.min((now-last)/1000,.08);last=now;draw(time);
    }
    frame=requestAnimationFrame(tick);
  }
  // The exact opening frame is already on screen. Let the navigation
  // finish before allocating a drawing surface or tracing 2,047 nodes.
  function sync() {
    cancelAnimationFrame(frame);
    if (document.hidden || root.hasAttribute('data-traverse') || !active) return;
    if (tree.getAnimations().some(a => a.animationName === 'home-art')) return;
    ctx ||= canvas.getContext('2d', {willReadFrequently:true});
    if (!ctx) return;
    const ratio = Math.min(2.5, devicePixelRatio || 1);
    const w = Math.round(canvas.clientWidth * ratio), h = Math.round(canvas.clientHeight * ratio);
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    draw(time);
    canvas.classList.add('painted');
    last = performance.now();
    if (!reduced.matches) frame = requestAnimationFrame(tick);
  }
  let pending;
  function schedule() {
    cancelAnimationFrame(pending);
    pending = requestAnimationFrame(sync);
  }
  tree.addEventListener('animationend',schedule);
  tree.addEventListener('animationcancel',schedule);
  tree.addEventListener('click', () => {
    // An odd stride visits every leaf once before returning to the first.
    path = (path + 391) % leaves;
    draw(time);
  });
  new ResizeObserver(schedule).observe(canvas);
  new IntersectionObserver(([entry])=>{active=entry.isIntersecting; schedule();}).observe(canvas);
  new MutationObserver(schedule).observe(root,{attributes:true,attributeFilter:['data-theme']});
  document.addEventListener('plenum-settled',schedule);
  document.addEventListener('visibilitychange',schedule);
  reduced.addEventListener('change',schedule);
})();
