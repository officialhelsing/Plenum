// Draw a brief, destination-specific current over a normal page navigation.
// No click handlers: links, new tabs, fragments and downloads stay native.
(() => {
  const root = document.documentElement;
  const reduced = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  const base = new URL('.', document.currentScript.src);
  const duration = 1320;
  const tau = Math.PI * 2;
  const {sin,cos,pow} = Math;
  let stop;
  function route(url) {
    const u = new URL(url);
    if (u.origin !== base.origin || !u.pathname.startsWith(base.pathname)) return null;
    return u.pathname.slice(base.pathname.length).replace(/index\.html$/, '');
  }

  // Read the same projection that belongs to the selected geometry page.
  function silhouette() {
    const img = document.querySelector('.form-detail .form-still');
    if (!img?.naturalWidth) return;
    const work = document.createElement('canvas');
    const w = work.width = 240, h = work.height = 200;
    const ctx = work.getContext('2d');
    ctx.drawImage(img,0,0,w,h);
    const rgba = ctx.getImageData(0,0,w,h).data;
    const white = rgba[0] > 150;
    const points = [];
    for (let k=0; k<w*h; k++) {
      const light = rgba[k*4+1];
      if (rgba[k*4+3] && (white ? 255-light : light)>43) points.push(k);
    }
    return points.length > 30 ? points : null;
  }

  function motif(path) {
    if (path === '') return 'wings';
    if (path === 'about.html') return 'spiral';
    if (path === 'research/') return 'ribbon';
    if (path === 'research/about.html') return 'orbits';
    if (path === 'research/p-vs-np.html') return 'branches';
    if (path === 'research/papers.html') return 'leaves';
    if (path.startsWith('research/paper-')) return 'signature';
    if (path === 'feuran.html') return 'wings';
    return 'projection';
  }

  function makeField(path,kind,width,height) {
    let seed = 71237;
    for (const letter of path) seed = (Math.imul(31,seed)+letter.charCodeAt(0))>>>0;
    const random = () => (seed = (Math.imul(1664525,seed)+1013904223)>>>0) / 4294967296;
    const aspect = width / height, short = Math.min(width,height);
    const count = Math.min(36000, Math.round(9500+width*height*.016));
    const field = new Float32Array(count*8);
    const signature = seed % 31, phase = random()*tau;
    const pattern = kind === 'projection' && silhouette();
    const horizontal = Math.min(width*.48,short*.91);
    for(let i=0,j=0;i<count;i++) {
      const u = random(), a = u*tau, side = i%2 ? -1 : 1, q = random()-.5;
      let x = 2*u-1, y, angle, r;
      switch(kind) {
        case 'spiral': {
          const lobe = i%4 * Math.PI/2;
          angle = 3.85*u + lobe;
          r = (.04+.29*u) * (1+.18*q);
          x = r*cos(angle); y = r*sin(angle); break;
        }
        case 'orbits':
          angle = side*.62;
          x = .37*cos(a)*cos(angle)-.125*sin(a)*sin(angle);
          y = .37*cos(a)*sin(angle)+.125*sin(a)*cos(angle)+.022*q; break;
        case 'branches': {
          // Smoothly split a single filament into 2, 4, 8, then 16 paths.
          y=0;
          for(let level=0;level<4;level++){
            const t = Math.min(1,Math.max(0,(u-.10-level*.195)*5.6));
            y += ((i>>level)&1?1:-1)*.133*pow(.51,level)*t*t*(3-2*t);
          }
          y += .014*sin(7*u)+q*.012; x*=.86; break;
        }
        case 'leaves': {
          const leaf = (i%11)/10-.5;
          y = .075*sin(3.9*x+.45) + leaf*(.29-.11*cos(x*3.9)) -.045*x;
          x *= .82-.10*leaf; break;
        }
        case 'signature': {
          const f = 2+signature%5;
          y = .085*sin(f*x+phase)+.067*sin((f+2.45)*x+.42)+q*.076*cos(x*f+phase);
          y += side*.035*sin(x*5.2+phase); x*=.88;break;
        }
        case 'projection':
          if (pattern) {
            const k = pattern[Math.floor(random()*pattern.length)];
            x = (k%240-120)/245; y = (Math.floor(k/240)-100)/245;
          } else {
            x = .35*cos(2*a+phase)+.085*cos(5*a);
            y = .23*sin(3*a)+.055*sin((signature%6+1)*a+phase);
          }
          break;
        case 'wings':
          x = side*(.014+u*.78);
          y = -.15*sin(u*3.85)+(i%3-1)*.14*u + q*.042;break;
        default:
          y = side*(.133*sin(3.6*x) + .051*x)+q*.078*cos(3*x+.6);
      }
      const compact = kind==='spiral' || kind==='orbits' || kind==='projection';
      const jitter = .005 + .043*pow(random(),3) + .25*pow(random(),20);
      const sx = compact ? short : horizontal, sy = short*(aspect<.8 ? .85 : 1);
      field[j++] = x*sx + short*jitter*(random()-.5);
      field[j++] = y*sy + short*jitter*(random()-.5);
      field[j++] = short*(.045+.31*random())*(.35+.65*random());
      field[j++] = short*(random()-.5)*(.18+.6*random());
      field[j++] = .36 + .9*random();
      field[j++] = (x + (random()-.5)*.85 + .03*sin(a*4)) > 0 ? 1 : 0;
      field[j++] = .16+pow(random(),4)*.83;
      field[j++] = (random()-.5)*.19;
    }
    return field;
  }

  function play(path,transition,reverse) {
    stop?.();
    const kind = motif(path);
    const canvas=document.createElement('canvas');
    canvas.setAttribute('aria-hidden','true');
    canvas.className='passage-dust';
    const ratio = Math.min(1.8, Math.max(1.15,devicePixelRatio), 1640/Math.max(innerWidth,innerHeight));
    const w=canvas.width=Math.round(innerWidth*ratio), h=canvas.height=Math.round(innerHeight*ratio);
    const ctx=canvas.getContext('2d');
    if (!ctx || !w || !h) { transition?.skipTransition(); return; }
    const image=ctx.createImageData(w,h), data=image.data;
    let field=makeField(path,kind,w,h);
    const source = document.querySelector('.form-detail .form-still');
    if (source && !source.naturalWidth) {
      source.decode().then(()=>{
        if (!closed && (!start || performance.now()-start < 180)) field=makeField(path,kind,w,h);
      }).catch(()=>{});
    }
    const day = root.dataset.theme==='light';
    const direction=reverse?-1:1;
    let frame, start, closed=false;
    const finish=()=>{
      if (closed) return;
      closed=true;
      cancelAnimationFrame(frame);
      canvas.remove();
      delete root.dataset.passage;
      root.style.removeProperty('--passage-time');
      stop=null;
    };
    stop=finish;
    root.dataset.passage=kind;
    root.style.setProperty('--passage-time',duration+'ms');
    document.body.append(canvas);

    function draw(now) {
      if (closed) return;
      start ??= now;
      const t = (now-start)/duration;
      if (t>=1 || reduced.matches || document.hidden) { finish(); return; }
      const blend = sin(Math.PI*t)**1.6;
      const flow=(2*t-1)*direction;
      const stretch = flow*flow*flow;
      const shimmer = .15*sin(t*tau);
      data.fill(0);
      for(let j=0;j<field.length;j+=8) {
        const f=flow+field[j+7], drift=field[j+2], curl=field[j+3];
        const x=(w*.5 + field[j] + f*drift*.54 + stretch*curl*1.55)|0;
        const y=(h*.5 + field[j+1] + f*curl*.52 + stretch*(field[j+1]+curl)*1.18 + shimmer*drift*.25)|0;
        if(x<1 || x>=w-1 || y<1 || y>=h-1) continue;
        const k=(y*w+x)*4, warm=field[j+5], power=field[j+6];
        const a=blend*power*field[j+4];
        data[k]=day ? (warm?122:37) : (warm?255:155);
        data[k+1]=day ? (warm?82:83) : (warm?214:208);
        data[k+2]=day ? (warm?35:133) : (warm?158:255);
        data[k+3]+=a*195;
        if (power>.88) {
          for(const offset of [-4,4,-4*w,4*w]) {
            const m=k+offset;
            data[m]=data[k]; data[m+1]=data[k+1]; data[m+2]=data[k+2];
            data[m+3]+=a*51;
          }
        }
      }
      ctx.putImageData(image,0,0);
      frame=requestAnimationFrame(draw);
    }
    const begin=()=>{if (!closed) frame=requestAnimationFrame(draw);};
    if (transition) transition.ready.then(begin,finish);
    else begin();
    setTimeout(finish,duration+1000);
  }

  function enter(event) {
    const transition = event.viewTransition;
    // The browser rejects ready when a transition is intentionally skipped.
    transition?.ready.catch(()=>{});
    const activation = window.navigation?.activation;
    const source = activation?.from?.url || document.referrer;
    const path = route(location.href);
    const type = performance.getEntriesByType('navigation')[0]?.type;
    if (reduced.matches || !source || route(source)===null || route(source)===path ||
        path===null || type==='reload' || root.hasAttribute('data-entrance') || location.hash==='#frontier') {
      transition?.skipTransition();
      return;
    }
    try {
      play(path,transition,activation?.navigationType==='traverse' &&
        activation.from.index > window.navigation.currentEntry.index);
    } catch { stop?.(); transition?.skipTransition(); }
  }
  if ('onpagereveal' in window) window.addEventListener('pagereveal',enter);
  else window.addEventListener('pageshow',enter);
  window.addEventListener('pagehide',()=>stop?.());
  window.addEventListener('pageswap',event=>{
    event.viewTransition?.ready.catch(()=>{});
    stop?.();
  });
})();
