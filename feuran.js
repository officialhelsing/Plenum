import { makeField } from './feuran-field.js';

const vertex = `#version 300 es
precision highp float;
in vec4 point;
in vec4 grain;
uniform float time, scale, response, fold;
uniform vec2 gaze;
uniform vec4 camera;
uniform float arrival, dispersal;
uniform vec3 turn;
out vec3 color;
mat2 rotate(float a) { float c=cos(a), s=sin(a); return mat2(c,s,-s,c); }

void main() {
  vec4 p = point;
  float reach = abs(p.x);
  float radius = length(p.xy - vec2(0., .08));
  float wave = radius - response;
  float echo = radius + response - 2.08;
  float pulse = exp(-wave*wave*90.) + .68*exp(-echo*echo*160.);
  // A slow fourth-axis rotation, followed by two perspective projections.
  // During the entrance the wings are almost edge-on in the x-w plane.
  p.xw = rotate(turn.x + fold*(1.52 + .34*point.z)) * p.xw;
  p.yw = rotate(turn.y + .94*fold) * p.yw;
  p.zw = rotate(turn.z - .81*fold) * p.zw;
  vec3 q = p.xyz * (3.8 / (3.8 - p.w));
  float feather = smoothstep(.06, .89, reach);
  q.y += feather * (.048*sin(time*.82 + 3.*reach) + .064*pulse);
  q.z += feather * .115*sin(time*.82 + 3.*reach + 1.5);
  q.xz = rotate(gaze.x + .158*sin(.39*time)) * q.xz;
  q.yz = rotate(gaze.y + .079*sin(.53*time)) * q.yz;
  q.y += .017*sin(.83*time);
  q.xy *= 4. / (4. - q.z);
  vec2 screen = q.xy * vec2(.817,.8987) * camera.xy + camera.zw;
  float loose = 0.;
  if (arrival >= 0. && arrival < 3.2) {
    // Start in two spatial currents. Each grain joins the rotating field
    // at a different time, from the spine out to the ends of the wings.
    float id = grain.w;
    float delay = .15 + .51*min(radius,1.) + .68*fract(id*371.7);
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
    screen = mix(stream.xy, screen, lock);
    screen.y += side*.19*sin(3.14159*lock)*cos(3.*drift);
  }
  // Release each grain on its own curved path, then retrace it on arrival.
  if (dispersal > 0.) {
    float seed = grain.w;
    float age = smoothstep(.35*fract(seed*93.1), 1., dispersal);
    float angle = seed*28.3 + age*1.6;
    float travel = age*(.055 + .54*pow(fract(seed*713.7), 2.));
    screen += vec2(cos(angle),sin(angle))*travel;
    screen.y += age*(.11 + .35*fract(seed*17.));
    screen.x += age*.18*sin(6.*point.y + 2.*age);
  }
  gl_Position = vec4(screen, 0., 1.);
  gl_PointSize = max(1.45, scale*grain.z);
  float weight = scale*grain.z/gl_PointSize;
  gl_PointSize *= 1.-.29*loose;
  float flow = .48 + .52*sin(8.*radius-time*1.32+point.w*3.);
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
    pulse *= .28;
    metal = mix(metal, (point.x<0. ? silver : gold)+.12, loose);
    edge = mix(edge, 1., loose);
  }
  if (dispersal > 0.) {
    density *= mix(1., .15 + 1.4*pow(fract(grain.w*31.1), 5.), dispersal);
  }
  color = density * edge * metal * (grain.y * weight * weight * (1.15 + .93*flow + 1.8*spark + 3.7*pulse));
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

function begin(host) {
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
  const field = makeField();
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
  const fold = location('fold');
  const camera = location('camera'), arrival = location('arrival');
  const skip = document.querySelector('.skip-entrance');
  let staging = root.dataset.entrance === 'pending';
  if (staging) root.dataset.entrance = 'playing';
  const end = 5.15;
  const ease = (a,b,v) => {
    const t = Math.max(0,Math.min(1,(v-a)/(b-a)));
    return t*t*(3-2*t);
  };
  const response = location('response'), scale = location('scale');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  let t = 0, pulse = -10, x = 0, y = 0, dx = 0, dy = 0;
  let visible = true, last = 0, frame = 0;
  let viewportWidth, viewportHeight, target;
  const dispersal = location('dispersal');
  const onHome = host.matches('a');
  const destination = onHome ? host : document.querySelector('.feuran-return');
  const motionOff = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  let depart = 0, enter = 0, navigation;
  function gather() {
    if (staging || motionOff.matches) return;
    root.dataset.entered = '';
    enter = performance.now();
    document.querySelector('.intro-copy, .torus article')?.animate?.(
      [{opacity: .28}, {opacity: 1}], {duration: 360, easing: 'ease-out'});
  }
  const previous = document.referrer && new URL(document.referrer);
  const fromOtherPage = previous && previous.origin === window.location.origin &&
    (previous.pathname === destination.pathname ||
     (!onHome && previous.pathname === destination.pathname + 'index.html'));
  if (fromOtherPage && performance.getEntriesByType('navigation')[0]?.type !== 'reload') gather();

  function clearDeparture() {
    clearTimeout(navigation);
    depart = enter = 0;
    delete root.dataset.dispersing;
  }
  window.addEventListener('pagehide', clearDeparture);
  window.addEventListener('pageshow', event => {
    if (event.persisted) { clearDeparture(); gather(); sync(); }
  });
  for (const link of onHome ? [host] : [destination, document.querySelector('.brand')]) {
    link.addEventListener('click', event => {
      if (event.defaultPrevented || event.button !== 0 || event.metaKey || event.ctrlKey ||
          event.shiftKey || event.altKey || motionOff.matches || gl.isContextLost() || staging) return;
      event.preventDefault();
      if (depart) return;
      depart = performance.now();
      root.dataset.dispersing = '';
      navigation = setTimeout(() => {
        window.location.assign(link.href);
        // Restore the scene if navigation was cancelled.
        navigation = setTimeout(clearDeparture, 1500);
      }, 240);
    });
  }
  function finish() {
    if (!staging) return;
    staging = false;
    reveal();
    pulse = -10;
    resize();
  }
  if (staging) {
    // A suspended background tab or stalled graphics driver must not block navigation.
    setTimeout(finish, 7800);
    skip.addEventListener('click',finish);
    document.addEventListener('keydown',event => {
      if (!staging || !['Escape','Enter',' ','Tab'].includes(event.key)) return;
      if (event.key !== 'Tab') event.preventDefault();
      finish();
    });
    window.addEventListener('pagehide',finish);
  }
  function draw() {
    gl.clear(gl.COLOR_BUFFER_BIT);
    let opening = 0;
    const now = performance.now();
    const dust = depart ? ease(0,240,now-depart) : enter ? 1-ease(0,420,now-enter) : 0;
    gl.uniform1f(dispersal, motionOff.matches ? 0 : dust);
    gl.uniform1f(arrival,staging ? t : -1);
    if (staging) {
      const settle = ease(3.48,end,t);
      const full = Math.min(viewportWidth*1.05,viewportHeight*1.14);
      const width = full*(1-settle) + target.width*settle;
      const x = (2*target.left+target.width)/viewportWidth - 1;
      const y = 1 - (2*target.top+target.height)/viewportHeight;
      gl.uniform4f(camera,width/viewportWidth,width/1.1/viewportHeight,x*settle,y*settle);
      gl.uniform1f(scale,canvas.width/viewportWidth*width/536);
      opening = .85*(1-ease(.57,2.95,t));
      if (t >= 4.35) {
        if (root.dataset.entrance !== 'settling') root.dataset.entrance = 'settling';
        root.style.setProperty('--arrival-copy',ease(4.35,end,t).toFixed(3));
      }
    } else {
      gl.uniform4f(camera,1,1,0,0);
      gl.uniform1f(scale,canvas.width/536);
    }
    gl.uniform1f(fold, opening*opening*(3-2*opening));
    gl.uniform1f(time, t);
    gl.uniform1f(response, staging ? (t-2.37)*1.08 : (t-pulse)*.67-.16);
    const attention = staging ? ease(3.48,end,t) : 1;
    gl.uniform2f(gaze,x*attention,y*attention);
    gl.uniform3f(turn,.29*sin(.48*t),.36*sin(.31*t),.48*sin(.23*t));
    gl.drawArrays(gl.POINTS,0,count);
  }
  const {sin} = Math;
  function resize() {
    if (gl.isContextLost()) return;
    viewportWidth = staging ? canvas.clientWidth : host.clientWidth;
    viewportHeight = staging ? canvas.clientHeight : host.clientHeight;
    target = host.getBoundingClientRect();
    const density = Math.min(Math.max(1.65,devicePixelRatio), 2130/Math.max(viewportWidth,viewportHeight));
    const width = Math.min(staging ? 2130 : 1848,Math.round(viewportWidth*density));
    if (!width) return;
    canvas.width = width;
    canvas.height = staging ? Math.round(viewportHeight*density) : Math.round(width/1.1);
    gl.viewport(0,0,width,canvas.height);
    draw();
    canvas.hidden = false;
    host.classList.add('ready');
  }
  function animate(now) {
    if (reduced.matches || !visible || document.hidden || gl.isContextLost()) return;
    frame = requestAnimationFrame(animate);
    if (now-last < 1000/36) return;
    const dt = last ? Math.min((now-last)*.001,.16) : 0;
    last = now;
    t += dt;
    if (staging && t >= end) finish();
    x += (dx-x)*(1-Math.exp(-dt*3.1));
    y += (dy-y)*(1-Math.exp(-dt*3.1));
    draw();
  }
  function sync() {
    cancelAnimationFrame(frame);
    last = 0;
    if (staging && reduced.matches) finish();
    if (!visible || document.hidden || gl.isContextLost()) return;
    if (!reduced.matches) frame = requestAnimationFrame(animate);
    else { t = x = y = 0; pulse = -10; draw(); }
  }
  const observer = new IntersectionObserver(([entry])=> { visible = entry.isIntersecting; sync(); });
  observer.observe(host);
  if (staging) {
    canvas.hidden = false;
    window.addEventListener('resize',()=>{ if (staging) resize(); });
  }
  new ResizeObserver(resize).observe(host);
  reduced.addEventListener('change',sync);
  document.addEventListener('visibilitychange',sync);
  document.addEventListener('pointermove',e=>{
    if (e.pointerType === 'touch') return;
    dx = .57*(.5 - e.clientX/innerWidth);
    dy = .39*(e.clientY/innerHeight-.5);
  });
  document.documentElement.addEventListener('pointerleave',()=>{dx=dy=0;});
  if (!onHome) host.addEventListener('click',()=>{
    if (reduced.matches) { pulse = pulse === -10 ? -.91 : -10; draw(); }
    else pulse = t;
  });
  canvas.addEventListener('webglcontextlost',()=>{
    finish();
    host.classList.remove('ready');
    canvas.hidden = true;
    poster(host);
    cancelAnimationFrame(frame);
  });
  resize();
}
begin(document.querySelector('.feuran'));
