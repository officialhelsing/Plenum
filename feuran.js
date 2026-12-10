import { makeField } from './feuran-field.js';

const vertex = `#version 300 es
precision highp float;
in vec4 point;
in vec4 grain;
uniform float time, scale, response, fold;
uniform vec2 gaze;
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
  gl_Position = vec4(q.xy*vec2(.817,.8987), 0., 1.);
  gl_PointSize = max(1.45, scale*grain.z);
  float weight = scale*grain.z/gl_PointSize;
  float flow = .48 + .52*sin(8.*radius-time*1.32+point.w*3.);
  float spark = pow(.5+.5*sin(grain.w*39.+time*1.69), 12.);
  vec3 silver = vec3(.39,.69,1.);
  vec3 gold = vec3(1.,.65,.28);
  float t = clamp(grain.x,0.,1.);
  vec3 metal = mix(silver,gold,t) + .19;
  float shoulder = length((point.xy - vec2(0.,.055))*vec2(.87,1.18));
  float density = .17 + .83*smoothstep(.047,.215,shoulder);
  float edge = 1.-smoothstep(.924,1.,max(abs(gl_Position.x),abs(gl_Position.y)));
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

// Preserve a response on devices that can only display the still.
function poster(host) {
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
  const response = location('response'), scale = location('scale');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  let t = 0, pulse = -10, x = 0, y = 0, dx = 0, dy = 0;
  let visible = true, last = 0, frame = 0;
  function draw() {
    gl.clear(gl.COLOR_BUFFER_BIT);
    const opening = reduced.matches || host.tagName === 'BUTTON' ? 0 : Math.max(0,1-t/2.8);
    gl.uniform1f(fold, opening*opening*(3-2*opening));
    gl.uniform1f(time, t);
    gl.uniform1f(response, (t - pulse)*.67 - .16);
    gl.uniform2f(gaze,x,y);
    gl.uniform3f(turn,.29*sin(.48*t),.36*sin(.31*t),.48*sin(.23*t));
    gl.drawArrays(gl.POINTS,0,count);
  }
  const {sin} = Math;
  function resize() {
    if (gl.isContextLost()) return;
    const width = Math.min(1848,Math.round(host.clientWidth * Math.max(1.65,devicePixelRatio)));
    if (!width) return;
    canvas.width = width;
    canvas.height = Math.round(width / 1.1);
    gl.viewport(0,0,width,canvas.height);
    gl.uniform1f(scale,width/536);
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
    x += (dx-x)*(1-Math.exp(-dt*3.1));
    y += (dy-y)*(1-Math.exp(-dt*3.1));
    draw();
  }
  function sync() {
    cancelAnimationFrame(frame);
    last = 0;
    if (!visible || document.hidden || gl.isContextLost()) return;
    if (!reduced.matches) frame = requestAnimationFrame(animate);
    else { t = x = y = 0; pulse = -10; draw(); }
  }
  const observer = new IntersectionObserver(([entry])=> { visible = entry.isIntersecting; sync(); });
  observer.observe(host);
  new ResizeObserver(resize).observe(host);
  reduced.addEventListener('change',sync);
  document.addEventListener('visibilitychange',sync);
  document.addEventListener('pointermove',e=>{
    if (e.pointerType === 'touch') return;
    dx = .57*(.5 - e.clientX/innerWidth);
    dy = .39*(e.clientY/innerHeight-.5);
  });
  document.documentElement.addEventListener('pointerleave',()=>{dx=dy=0;});
  host.addEventListener('click',()=>{
    if (reduced.matches) { pulse = pulse === -10 ? -.91 : -10; draw(); }
    else pulse = t;
  });
  canvas.addEventListener('webglcontextlost',()=>{
    host.classList.remove('ready');
    canvas.hidden = true;
    poster(host);
    cancelAnimationFrame(frame);
  });
  resize();
}
begin(document.querySelector('.feuran'));
