import { createSolo } from './feuran-solo.js?v=3';
import { makeField } from './feuran-field.js';

const vertex = `#version 300 es
precision highp float;
in vec4 point;
in vec4 grain;
uniform float time, scale, response, fold;
uniform vec2 gaze;
uniform vec4 camera;
uniform float arrival, dispersal, flightTime, portrait;
uniform vec3 turn, play;
out vec3 color;
mat2 rotate(float a) { float c=cos(a), s=sin(a); return mat2(c,s,-s,c); }

void main() {
  vec4 p = point;
  float reach = abs(p.x);
  float radius = length(p.xy - vec2(0., .08));
  float wave = radius - response;
  float echo = radius + response - 2.08;
  // Let the returning wave lose energy as it reaches the core.
  float pulse = response < -1. ? 0. : (exp(-wave*wave*77.) +
      .59*exp(-echo*echo*96.)*smoothstep(.02,.49,radius));
  // A slow fourth-axis rotation, followed by two perspective projections.
  // During the entrance the wings are almost edge-on in the x-w plane.
  p.xw = rotate(turn.x + fold*(1.52 + .34*point.z)) * p.xw;
  p.yw = rotate(turn.y + .94*fold) * p.yw;
  p.zw = rotate(turn.z - .81*fold) * p.zw;
  vec3 q = p.xyz * (3.8 / (3.8 - p.w));
  float feather = smoothstep(.06, .89, reach);
  q.y += feather * (.048*sin(time*.82 + 3.*reach) + .064*pulse);
  q.z += feather * .115*sin(time*.82 + 3.*reach + 1.5);
  // A wingbeat lifts the tips first. The trailing filaments follow in depth.
  q.y += feather * play.y;
  q.z += feather * play.z;
  q.xy = rotate(play.x) * q.xy;
  q.xz = rotate(gaze.x + .158*sin(.39*time)) * q.xz;
  q.yz = rotate(gaze.y + .079*sin(.53*time)) * q.yz;
  q.y += .017*sin(.83*time);
  q.xy *= 4. / (4. - q.z);
  vec2 screen = q.xy * vec2(.817,.8987) * camera.xy + camera.zw;
  float loose = 0.;
  if (arrival >= 0. && arrival < 3.2) {
    // Start in two spatial currents. Each grain joins the rotating field
    // at a different time, without a radial wave of light.
    float id = grain.w;
    float delay = .18 + .92*fract(id*371.7) + .17*fract(id*73.9);
    float lock = smoothstep(delay, delay+1.77, arrival);
    loose = 1.-lock;
    float drift = id * 2. - 1.;
    float depth = fract(id*137.11)-.5;
    float side = point.x < 0. ? -1. : 1.;
    float theta = 4.6*drift + 1.36*arrival + point.w*1.4;
    vec3 stream = vec3(1.32*drift,
      side*(.29*sin(theta)+.22*drift) + .15*point.y + .14*depth,
      .32*cos(theta)+.41*depth);
    stream.xz = rotate(.23*arrival)*stream.xz;
    stream.xy *= 1.65 / (1.65-stream.z);
    float scatter = pow(fract(id*89.3),5.);
    stream.xy += scatter * vec2(point.y, point.x) * 1.9;
    // Bend each trajectory across the current. Its tangent settles with
    // the easing at both ends, including when mobile puts the link below.
    vec2 delta = screen - stream.xy;
    vec2 bend = vec2(-delta.y,delta.x)*(.16*side + .08*depth);
    screen = mix(stream.xy, screen, lock) + bend*(4.*lock*(1.-lock));
  }
  // The wings sweep out into two crossing currents. A lighter veil of
  // off-axis grains reaches all four corners, even on tall phone screens.
  if (dispersal > 0.) {
    float seed = grain.w;
    float u = fract(seed * 231.7)*2.-1.;
    float v = fract(seed * 97.31)*2.-1.;
    float phase = (flightTime-.5)*1.08;
    float side = point.x < 0. ? -1. : 1.;
    float x = 1.12*u + phase*.36*side;
    float wisps = sin(5.5*u + 1.8*phase + 2.9*point.w);
    float y = side*(.25*sin(2.74*x + .6*phase) + .10*x)
            + .19*point.y + .063*wisps + .052*v;
    vec2 sweep = vec2(x,y);
    float scatter = pow(fract(71.29*seed), 6.);
    sweep += scatter * vec2(.52*v, 1.15*sin(seed*621.4 + phase));
    // Turn the ribbon along the long axis of a phone.
    sweep = mix(sweep, vec2(sweep.y, -.84*sweep.x), portrait);
    float phaseIn = smoothstep(.075*fract(seed*325.),1.,dispersal);
    screen = mix(screen,sweep,phaseIn);
    screen.y += .115*side*sin(phaseIn*3.14159)*cos(3.*u+phase);
  }
  gl_Position = vec4(screen, 0., 1.);
  gl_PointSize = max(1.45, scale*grain.z);
  float weight = scale*grain.z/gl_PointSize;
  gl_PointSize *= 1.-.29*loose;
  // Independent glints keep the surface alive without a traveling light band.
  float spark = pow(.5+.5*sin(grain.w*39.+time*1.69), 12.);
  vec3 silver = vec3(.39,.69,1.);
  vec3 gold = vec3(1.,.65,.28);
  float t = clamp(grain.x,0.,1.);
  vec3 metal = mix(silver,gold,t) + .19;
  float shoulder = length((point.xy - vec2(0.,.055))*vec2(.87,1.18));
  float density = .17 + .83*smoothstep(.047,.215,shoulder);
  float edge = 1.-smoothstep(.924,1.,max(abs(gl_Position.x),abs(gl_Position.y)));
  if (arrival >= 0.) {
    float opening = smoothstep(0.,.38,arrival);
    float dust = (.43 + 1.48*pow(fract(grain.w*61.7),6.)) * (1.-.74*smoothstep(.78,1.92,arrival));
    density = mix(density, dust, loose) * opening;

    metal = mix(metal, (point.x<0. ? silver : gold)+.12, loose);
    edge = mix(edge, 1., loose);
  }
  if (dispersal > 0.) {
    float glint = pow(.5+.5*sin(61.2*grain.w + 5.*flightTime), 14.);
    float veil = smoothstep(0.,1.,dispersal);
    density = mix(density, .082 + .63*pow(fract(grain.w*31.1), 8.) + .55*glint, veil);
    metal = mix(metal, (point.x < 0. ? silver : gold)+.12, veil);
    edge = mix(edge, 1., veil);
  }
  color = density * edge * metal * (grain.y * weight * weight * (1.60 + 1.15*spark + 3.7*pulse));
}`;

const fragment = `#version 300 es
precision mediump float;
in vec3 color;
out vec4 outColor;
void main(){
  vec2 d = 2.*gl_PointCoord-1.;
  float f = max(0.,1.-dot(d,d));
  outColor = vec4(color*f*f,1.);
}`;

const root = document.documentElement;
function reveal() {
  if (!root.hasAttribute('data-entrance')) return;
  root.dataset.entered = '';
  delete root.dataset.entrance;
  root.style.removeProperty('--arrival-copy');
  document.dispatchEvent(new Event('feuran-ready'));
}

// Preserve a response on devices that can only display the still.
function poster(host) {
  reveal();
  if (host.tagName !== 'BUTTON') return;
  host.addEventListener('click', () => {
    if (matchMedia('(prefers-reduced-motion: reduce)').matches) {
      host.classList.toggle('lit');
    } else {
      host.animate([{opacity:1},{opacity:.54},{opacity:1},{opacity:.8},{opacity:1}],
        {duration:1300, easing:'ease-in-out'});
    }
  });
}

function begin(host, points) {
  const canvas = host.querySelector('canvas');
  const gl = canvas.getContext('webgl2', {alpha:false, antialias:false, powerPreference:'low-power'});
  if (!gl) return poster(host);
  const program = gl.createProgram();
  for (const [kind, source] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]) {
    const shader = gl.createShader(kind);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    gl.attachShader(program, shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) return poster(host);
  gl.useProgram(program);
  const field = points ?? makeField();
  const count = field.length / 8;
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  gl.bufferData(gl.ARRAY_BUFFER, field, gl.STATIC_DRAW);
  for (const [name, offset] of [['point',0],['grain',16]]) {
    const attr = gl.getAttribLocation(program,name);
    gl.vertexAttribPointer(attr,4,gl.FLOAT,false,32,offset);
    gl.enableVertexAttribArray(attr);
  }
  gl.enable(gl.BLEND);
  gl.blendFunc(gl.ONE,gl.ONE);
  const location = name => gl.getUniformLocation(program, name);
  const time = location('time'), turn = location('turn'), gaze = location('gaze');
  const fold = location('fold'), play = location('play');
  const camera = location('camera'), arrival = location('arrival');
  const skip = document.querySelector('.skip-entrance');
  let staging = root.dataset.entrance === 'pending';
  if (staging) root.dataset.entrance = 'playing';
  const end = 3.55;
  const flightDuration = 3080;
  const ease = (a,b,v) => {
    const t = Math.max(0,Math.min(1,(v-a)/(b-a)));
    return t*t*(3-2*t);
  };
  const response = location('response'), scale = location('scale');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  let pulseSpeed = .67;
  let t = 0, pulse = -10, x = 0, y = 0, dx = 0, dy = 0;
  let visible = true, last = 0, frame = 0;
  let viewportWidth, viewportHeight;
  const dispersal = location('dispersal');
  const flightTime = location('flightTime'), portrait = location('portrait');
  const motionOff = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  let flight, alternate;
  let compass = host.querySelector('.feuran-compass');
  const onHome = () => host.matches('a');
  const pageURL = home => new URL(home ? './' : 'feuran.html', window.location.href);
  const metadata = 'title, link[rel="canonical"], meta[name="description"], meta[property^="og:"]';
  const readPage = doc => ({
    main: doc.querySelector('main'),
    head: [...doc.head.querySelectorAll(metadata)],
    current: doc.querySelector('.mast nav a').getAttribute('aria-current')
  });

  // Keep the other page ready. The links remain native if it cannot be loaded.
  async function preload() {
    const url = pageURL(!onHome());
    const response = await fetch(url);
    if (!response.ok || response.redirected) return;
    const doc = new DOMParser().parseFromString(await response.text(), 'text/html');
    const page = readPage(doc);
    if (page.main?.matches('.landing-angel-only')) return;
    if (!page.main?.querySelector('.feuran canvas') ||
        page.main.matches('.landing') === onHome()) return;
    if (onHome()) {
      const css = doc.querySelector('link[href="clifford-torus.css"]');
      if (!css) return;
      await new Promise((resolve, reject) => {
        const sheet = document.createElement('link');
        sheet.rel = 'stylesheet';
        sheet.href = css.getAttribute('href');
        sheet.onload = resolve;
        sheet.onerror = reject;
        document.head.append(sheet);
      });
    }
    page.main.querySelector('.feuran canvas').remove();
    alternate = page;
  }
  if (!motionOff.matches && !host.hasAttribute('data-feuran-destination') && !document.querySelector('.mast .feuran-name')) preload().catch(() => {});

  function swap() {
    const old = readPage(document);
    const next = alternate;
    alternate = old;
    observer.unobserve(host);
    sizing.unobserve(host);
    host.classList.remove('ready');
    old.main.replaceWith(next.main);
    for (const element of old.head) element.remove();
    document.head.append(...next.head);
    const nav = document.querySelector('.mast nav a');
    if (next.current) nav.setAttribute('aria-current', next.current);
    else nav.removeAttribute('aria-current');
    host = next.main.querySelector('.feuran');
    compass = host.querySelector('.feuran-compass');
    host.classList.add('ready');
    window.scrollTo(0,0);
    if (flight.push) history.pushState(null, '', pageURL(onHome()));
    // Choose the final headline before revealing the new layout. A different
    // number of lines changes the position of the figure on small screens.
    if (onHome()) document.dispatchEvent(new Event('plenum-home'));
    else {
      document.dispatchEvent(new Event('plenum-feuran'));
      import('./feuran-dust.js?v=1').catch(() => {});
    }
    flight.swapped = true;
  }

  function land() {
    if (!flight) return;
    if (!flight.swapped) swap();
    flight = null;
    pulse = -10;
    delete root.dataset.flight;
    root.style.removeProperty('--flight-copy');
    sizing.observe(host);
    observer.observe(host);
    const main = host.closest('main');
    main.tabIndex = -1;
    main.focus({preventScroll:true});
    main.removeAttribute('tabindex');
  }

  function fly(push) {
    solo.close();
    flight = {last: performance.now(), swapped: false, push, progress: 0};
    root.dataset.entered = '';
    root.dataset.flight = '';
    if (!visible) { visible = true; sync(); }
  }
  document.addEventListener('click', event => {
    const link = event.target.closest('a');
    if (!link || event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey ||
        event.altKey || event.shiftKey || link.target || !alternate || staging ||
        motionOff.matches || gl.isContextLost()) return;
    if (onHome() ? link !== host : !link.matches('.feuran-return, .brand')) return;
    event.preventDefault();
    if (flight) return;
    // Only activating the figure sends a ripple. Ordinary navigation stays quiet.
    if (link === host) {
      pulse = t;
      pulseSpeed = 1.18;
    }
    fly(true);
  });
  window.addEventListener('popstate', () => {
    if (!alternate) return;
    if (flight) { flight.push = false; land(); }
    const home = !window.location.pathname.endsWith('/feuran.html');
    if (home === onHome()) return;
    fly(false);
    if (motionOff.matches) land();
  });
  window.addEventListener('pagehide', () => { if (flight) land(); });
  function finish() {
    if (!staging) return;
    staging = false;
    reveal();
  }
  if (staging) {
    // A suspended background tab or stalled graphics driver must not block navigation.
    setTimeout(finish, 6500);
    skip.addEventListener('click',finish);
    document.addEventListener('keydown',event => {
      if (!staging || !['Escape','Enter',' ','Tab'].includes(event.key)) return;
      if (event.key !== 'Tab') event.preventDefault();
      finish();
    });
    window.addEventListener('pagehide',finish);
  }
  // Use the particle clock, including its pauses. The compass travels with
  // the same projected centre even while the figure flies across the page.
  function orientCompass(box, target, wave, attention, dust) {
    if (!compass || !box.width) return;
    const dial = compass.firstElementChild;
    if (motionOff.matches) {
      compass.style.transform = compass.style.opacity = dial.style.transform = '';
      return;
    }
    const beat = sin(.82*t + 2.35);
    const rise = -.5 * target.height * .8987 * .017 * sin(.83*t);
    const left = target.left - box.left + (target.width - box.width)/2;
    const top = target.top - box.top + (target.height - box.height)/2 + rise;
    // A click sends a glint to the rim just as the wing ripple reaches it.
    const glint = pulse < 0 ? 0 : Math.exp(-17 * (wave - .97)**2);
    const unfolding = staging ? 1 - attention : 0;
    const turn = .099*sin(.48*t) + .043*beat + .48*x*attention - (target.bank || 0)
      - .32*unfolding + (flight?.swapped ? -.26 : .26)*dust;
    const size = target.width/box.width * (1 + .011*beat + .019*glint - .095*unfolding + .055*dust);
    const tiltX = y*attention + .079*sin(.53*t);
    const tiltY = .72*x*attention + .158*sin(.39*t);
    compass.style.transform = `translate3d(${left}px,${top}px,0) rotateX(${tiltX}rad) rotateY(${tiltY}rad) rotate(${turn}rad) scale(${size})`;
    // Let the minute marks slip under the four bearings as they turn.
    dial.style.transform = `rotate(${-.036*t - 1.52*turn + .046*glint}rad)`;
    compass.style.opacity = (.61 + .33*glint) * (1 - ease(.2,.87,dust)) *
      (staging ? ease(1.87,end,t) : 1);
  }
  function draw() {
    gl.clear(gl.COLOR_BUFFER_BIT);
    let opening = 0;
    const progress = flight?.progress ?? 0;
    // Ease once in the shader. Each half now has the entire time to travel.
    const dust = 2*Math.min(progress,1-progress);
    const soften = ease(0,1,dust);
    gl.uniform1f(dispersal, dust);
    gl.uniform1f(flightTime, progress);
    gl.uniform1f(portrait, 1-ease(.70,1.12,viewportWidth/viewportHeight));
    gl.uniform1f(arrival,staging ? t : -1);
    // Keep the same framebuffer, projection and point scale after arrival.
    // Only the particles move. The link remains the on-page hit target.
    const box = host.getBoundingClientRect();
    const target = solo.pose(box, viewportWidth, viewportHeight);
    gl.uniform3f(play, target.bank || 0, target.lift || 0, target.depth || 0);
    const cx = (2*target.left+target.width)/viewportWidth - 1;
    const cy = 1 - (2*target.top+target.height)/viewportHeight;
    const span = Math.sqrt(viewportWidth * viewportHeight);
    const loose = staging ? 1-ease(.2,2.8,t) : soften;
    gl.uniform4f(camera,target.width/viewportWidth,target.height/viewportHeight,cx,cy);
    gl.uniform1f(scale,canvas.width/viewportWidth*(target.width*(1-loose)+span*.83*loose)/536);
    if (staging) {
      opening = .85*(1-ease(.38,2.75,t));
      if (t >= 2.15) {
        if (root.dataset.entrance !== 'settling') root.dataset.entrance = 'settling';
        root.style.setProperty('--arrival-copy',ease(2.15,end,t).toFixed(3));
      }
    }
    gl.uniform1f(fold, opening*opening*(3-2*opening));
    gl.uniform1f(time, t);
    const wave = (t-pulse)*pulseSpeed-.16;
    gl.uniform1f(response, pulse === -10 || wave > 2.45 ? -10 : wave);
    const attention = staging ? ease(1.86,end,t) : 1;
    orientCompass(box, target, wave, attention, soften);
    gl.uniform2f(gaze,x*attention,y*attention);
    gl.uniform3f(turn,.29*sin(.48*t),.36*sin(.31*t),.48*sin(.23*t));
    gl.drawArrays(gl.POINTS,0,count);
  }
  const {sin} = Math;
  function resize() {
    if (gl.isContextLost()) return;
    viewportWidth = canvas.clientWidth;
    viewportHeight = canvas.clientHeight;
    // Reallocate only when the viewport itself changes.
    const density = Math.min(Math.max(1.65,devicePixelRatio), 2130/Math.max(innerWidth,innerHeight));
    const width = Math.round(viewportWidth*density);
    if (!width) return;
    const height = Math.round(viewportHeight*density);
    if (width !== canvas.width) canvas.width = width;
    if (height !== canvas.height) canvas.height = height;
    gl.viewport(0,0,width,canvas.height);
    draw();
  }
  function animate(now) {
    if (reduced.matches || !visible || document.hidden || gl.isContextLost()) return;
    frame = requestAnimationFrame(animate);
    if (now-last < 1000/65) return;
    if (flight) {
      // Do not jump across the entire field after a late compositor frame.
      const elapsed = Math.min(42, Math.max(0, now-flight.last));
      flight.last = now;
      const progress = Math.min(1, flight.progress + elapsed/flightDuration);
      flight.progress = progress;
      root.style.setProperty('--flight-copy', (1-ease(.04,.49,Math.min(progress,1-progress))).toFixed(3));
      if (!flight.swapped && progress >= .5) swap();
      if (progress >= 1) land();
    }
    const dt = last ? Math.min((now-last)*.001,.045) : 0;
    last = now;
    t += dt;
    solo.step(dt);
    if (staging && t >= end) finish();
    x += (dx-x)*(1-Math.exp(-dt*3.1));
    y += (dy-y)*(1-Math.exp(-dt*3.1));
    draw();
  }
  function sync() {
    cancelAnimationFrame(frame);
    last = 0;
    if (staging && reduced.matches) finish();
    if (flight && motionOff.matches) land();
    if (!visible || document.hidden || gl.isContextLost()) return;
    if (!reduced.matches) frame = requestAnimationFrame(animate);
    else { t = x = y = 0; pulse = -10; draw(); }
  }
  const observer = new IntersectionObserver(([entry])=> {
    if (entry.target !== host || flight || solo.active) return;
    if (visible === entry.isIntersecting) return;
    visible = entry.isIntersecting;
    sync();
  });
  observer.observe(host);
  // The surface stays in the same stacking context for the lifetime of the
  // document, including the last animation frame and the first idle frame.
  canvas.classList.add('feuran-field');
  document.body.prepend(canvas);
  canvas.hidden = false;
  host.classList.add('ready');
  window.addEventListener('resize',resize);
  window.addEventListener('scroll',()=>{ if (reduced.matches) draw(); },{passive:true});
  const sizing = new ResizeObserver(resize);
  sizing.observe(host);
  reduced.addEventListener('change',sync);
  document.addEventListener('visibilitychange',sync);
  document.addEventListener('pointermove',e=>{
    if (e.pointerType === 'touch') return;
    dx = .57*(.5 - e.clientX/innerWidth);
    dy = .39*(e.clientY/innerHeight-.5);
  });
  document.documentElement.addEventListener('pointerleave',()=>{dx=dy=0;});
  document.addEventListener('click',event=>{
    if (flight || onHome() || !host.contains(event.target)) return;
    pulseSpeed = .67;
    if (reduced.matches) { pulse = pulse === -10 ? -.91 : -10; draw(); }
    else pulse = t;
  });
  solo.connect(() => {
    visible = true;
    sync();
  }, () => {
    pulseSpeed = 1.17;
    pulse = t;
  });
  canvas.addEventListener('webglcontextlost',()=>{
    solo.disconnect();
    finish();
    land();
    compass?.removeAttribute('style');
    compass?.firstElementChild.removeAttribute('style');
    host.classList.remove('ready');
    canvas.hidden = true;
    poster(host);
    cancelAnimationFrame(frame);
  });
  resize();
  sync();
}
let started = false;
let fieldWorker, points;
function start() {
  if (started) return;
  started = true;
  fieldWorker?.terminate();
  begin(document.querySelector('.feuran'), points);
  points = undefined;
}
// The wing control can still start immediately, even during a return visit.
const solo = createSolo(start);
if (root.hasAttribute('data-entrance')) start();
else {
  function resume() {
    if (started || document.hidden || fieldWorker || root.hasAttribute('data-traverse')) return;
    requestAnimationFrame(() => { if (!document.hidden) start(); });
  }
  function prepared(event) {
    fieldWorker?.terminate();
    fieldWorker = undefined;
    points = event?.data;
    resume();
  }
  // Sample the same particles away from the UI thread while the poster is visible.
  if (root.hasAttribute('data-entered') && window.Worker) {
    try {
      fieldWorker = new Worker(new URL('./feuran-sample.js', import.meta.url), {type:'module'});
      fieldWorker.onmessage = prepared;
      fieldWorker.onerror = () => prepared();
    } catch { fieldWorker = undefined; }
  }
  document.addEventListener('plenum-settled',resume);
  document.addEventListener('visibilitychange',resume);
  window.addEventListener('pageshow',resume);
  requestAnimationFrame(resume);
}
