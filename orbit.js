import { knotMesh } from './orbit-shape.mjs?v=fold-1';

const figure = document.querySelector('.orbit');
const canvas = figure.querySelector('canvas');
const motion = matchMedia('(prefers-reduced-motion: no-preference)');
const period = 32000;
// The opaque canvas covers the still. Keep it underneath for browsers
// that omit the GPU layer from page captures or lose the graphics context.
const gl = canvas.getContext('webgl2', {
  alpha: false, antialias: true, powerPreference: 'low-power'
});

const vertex = `#version 300 es
layout(location=0) in vec3 parameter;
uniform float phase;
uniform vec2 tilt;
uniform float aspect;
uniform bool shadowPass;
out vec2 uv;
out vec3 point;
out vec3 normal;
out vec3 shadowCoord;

const float TAU = 6.283185307;
mat2 rotation(float angle) {
  return mat2(cos(angle), sin(angle), -sin(angle), cos(angle));
}

// A (1,3) band of the Clifford torus in the unit 3-sphere.
// Both coordinate pairs have radius 1/sqrt(2). The four mesh patches
// cover one period, with the same point and tangent at both ends.
vec3 surface(float u, float v) {
  float t = TAU * u * .25;
  float a = t + .305*v;
  float b = 3.*t - .305*v;
  vec4 q = .7071067812 * vec4(cos(a), sin(a), cos(b), sin(b));

  // Plane rotations in R^4 preserve the surface and its intrinsic distances.
  q.xz = rotation(.72 + .19*sin(phase))*q.xz;
  q.yw = rotation(-.72 + .18*sin(2.*phase))*q.yw;
  q.xw = rotation(.90 + phase)*q.xw;
  q.yz = rotation(.66 + .35*sin(2.*phase-.4))*q.yz;

  // Perspective from the w axis into 3D. The numerator fits the projected
  // unit 3-sphere into a unit ball for every angle of the rotation.
  const float eye = 2.0;
  return q.xyz * (sqrt(eye*eye-1.) / (eye-q.w));
}

void main() {
  float u = parameter.x + parameter.z;
  float v = 2.*parameter.y - 1.;
  point = surface(u,v);
  vec3 along = surface(u+.0008,v) - surface(u-.0008,v);
  vec3 across = surface(u,v+.002) - surface(u,v-.002);
  normal = normalize(cross(along,across));
  mat2 spin = rotation(.1+.14*sin(phase));
  mat2 pitch = rotation(.135+.17*sin(phase+.3)+tilt.y);
  mat2 yaw = rotation(-.135+.18*cos(phase+.4)-tilt.x);
  point.xy=spin*point.xy;
  point.yz=pitch*point.yz;
  point.xz=yaw*point.xz;
  normal.xy=spin*normal.xy;
  normal.yz=pitch*normal.yz;
  normal.xz=yaw*normal.xz;
  float distance = 6.-point.z;
  gl_Position = vec4(point.xy*(6./1.105)/vec2(max(aspect,1.),max(1./aspect,1.)),-2.*point.z,distance);
  vec3 lamp = normalize(vec3(-.46,.66,1.));
  vec3 right = normalize(cross(vec3(0.,1.,0.),lamp));
  vec3 up = cross(lamp,right);
  vec3 lampSpace = vec3(dot(right,point),dot(up,point),-dot(lamp,point))/1.45;
  shadowCoord = lampSpace*.5+.5;
  if (shadowPass) gl_Position = vec4(lampSpace,1.);
  uv = vec2(u,parameter.y);
}`;

const fragment = `#version 300 es
precision highp float;
in vec3 point;
in vec3 normal;
in vec2 uv;
in vec3 shadowCoord;
uniform float phase;
uniform float lightTheme;
uniform float fibers;
uniform bool shadowPass;
uniform highp sampler2DShadow shadowMap;
out vec4 color;

float falloff(float x, float width) {
  float a = x/width;
  return exp(-a*a);
}

float stripe(float x, float width) {
  // Fade individual fibers into their average brightness near a folded edge.
  float pixel = max(fwidth(x), .001);
  float d = abs(fract(x+.5)-.5);
  float f = 1.-smoothstep(width-.5*pixel,width+.5*pixel,d);
  return mix(f,2.*width,smoothstep(.42,1.,pixel));
}

void main() {
  if (shadowPass) { color=vec4(0.); return; }
  vec3 N = normalize(normal);
  vec3 V = normalize(vec3(0.,0.,6.) - point);
  N = faceforward(N,-V,N);
  vec3 R = reflect(-V,N);
  float rim = pow(max(0.,1.-abs(dot(N,V))),2.4);
  float u = uv.x*6.2831853;
  float v = uv.y;
  float edge = min(v,1.-v);
  float seam = 1.-smoothstep(.003,.006+fwidth(v),edge);
  float key = dot(R,normalize(vec3(-.38,.93,.3))) + .23*point.y;
  float fill = dot(R,normalize(vec3(.81,.49,-.2))) - .2*point.x;
  float silk = stripe(v*fibers,.108);
  float hair = stripe(v*fibers*2.,.10);
  float broad = falloff(key-.46,.34);
  float high = falloff(key-.54,.078) + .62*falloff(fill+.65,.055);
  float halo = falloff(fill+.61,.24);
  float trace = falloff(sin(u*.5 - phase + v*.9),.21);
  float sheen = .5+.5*cos(u-.5+2.9*v);
  float exposure = .13 + .92*broad + .36*halo + .88*rim + .24*trace;
  vec3 pearl = mix(vec3(.61,.79,.88),vec3(1.,.95,.854),.5+.5*sin(u*.75+1.1*v+phase));
  vec3 prism = .57+.43*cos(vec3(.0,2.1,4.2)+dot(N,vec3(1.3,-2.4,1.5))*2.0+v*2.);
  vec3 tint = mix(pearl,prism,.11*falloff(edge,.15)+.045*rim);
  float lit = 0.;
  for(int i=0; i<8; i++) {
    float a = float(i)*2.399963;
    vec2 offset = vec2(cos(a),sin(a))*sqrt((float(i)+.5)/8.)*.012;
    lit+=.125*texture(shadowMap,vec3(shadowCoord.xy+offset,shadowCoord.z-.004));
  }
  float body = (.045 + .08*sheen + .355*exposure) * (.95-.095*hair);
  float ribs = silk*(.43+.56*exposure+.12*trace);
  float light = body + ribs + .18*high + seam*.72;
  vec3 col = light*tint*mix(.38,1.,lit) + vec3(.08)*high + .27*seam + vec3(.11,.14,.16)*falloff(key-.43,.20);
  vec3 day = mix(vec3(.10,.13,.15),tint,clamp(.78*light,0.,1.)) * mix(.54,1.,lit) + high*.31;
  day = mix(day, vec3(.22,.25,.28), .42*seam);
  color=vec4(mix(col,day,lightTheme),1.);
}`;

function renderer() {
  if (!gl) return null;
  const program = gl.createProgram();
  for (const [type, source] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]]) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) return null;
    gl.attachShader(program, shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) return null;
  gl.useProgram(program);
  const mesh = knotMesh();
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  gl.bufferData(gl.ARRAY_BUFFER, mesh.vertices, gl.STATIC_DRAW);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer());
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, mesh.indices, gl.STATIC_DRAW);
  gl.enable(gl.DEPTH_TEST);
  const phase = gl.getUniformLocation(program, 'phase');
  const tilt = gl.getUniformLocation(program, 'tilt');
  const aspect = gl.getUniformLocation(program, 'aspect');
  const fibers = gl.getUniformLocation(program, 'fibers');
  const theme = gl.getUniformLocation(program, 'lightTheme');
  const shadowPass = gl.getUniformLocation(program, 'shadowPass');
  const shadowSize = 1024;
  function depthTexture(size) {
    const texture = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, texture);
    gl.texStorage2D(gl.TEXTURE_2D, 1, gl.DEPTH_COMPONENT24, size, size);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    return texture;
  }
  const emptyDepth = depthTexture(1);
  const depth = depthTexture(shadowSize);
  const shadowBuffer = gl.createFramebuffer();
  gl.bindFramebuffer(gl.FRAMEBUFFER, shadowBuffer);
  gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, depth, 0);
  gl.drawBuffers([gl.NONE]);
  gl.readBuffer(gl.NONE);
  if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) return null;
  return elapsed => {
    const w = figure.clientWidth, h = figure.clientHeight;
    if (!w || !h) return;
    // Keep the weave legible in CSS pixels, independent of display density.
    // Cap the backing store on high-DPI phones and large monitors.
    const scale = Math.min(2.5, Math.max(1.5, devicePixelRatio || 1), Math.sqrt(1400000/(w*h)));
    const width = Math.max(1, Math.round(w*scale));
    const height = Math.max(1, Math.round(h*scale));
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
    }
    gl.uniform1f(phase, elapsed * 2 * Math.PI / period);
    gl.uniform2f(tilt, lean.x, lean.y);
    gl.uniform1f(aspect, width / height);
    gl.uniform1f(fibers, Math.max(14, Math.min(27, Math.round(Math.min(w,h)/19))));
    const day = document.documentElement.dataset.theme === 'light' ? 1 : 0;
    gl.uniform1f(theme, day);
    gl.bindFramebuffer(gl.FRAMEBUFFER, shadowBuffer);
    gl.bindTexture(gl.TEXTURE_2D, emptyDepth);
    gl.viewport(0, 0, shadowSize, shadowSize);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    gl.uniform1i(shadowPass, 1);
    gl.drawElements(gl.TRIANGLES, mesh.indices.length, gl.UNSIGNED_SHORT, 0);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.bindTexture(gl.TEXTURE_2D, depth);
    gl.uniform1i(shadowPass, 0);
    gl.viewport(0, 0, width, height);
    gl.clearColor(day, day, day, 1);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.drawElements(gl.TRIANGLES, mesh.indices.length, gl.UNSIGNED_SHORT, 0);
  };
}

const lean = {x: 0, y: 0};
const target = {x: 0, y: 0};
figure.addEventListener('pointermove', event => {
  if (!motion.matches || event.pointerType !== 'mouse') return;
  const box = figure.getBoundingClientRect();
  target.x = .30 * ((event.clientX - box.left) / box.width - .5);
  target.y = .24 * ((event.clientY - box.top) / box.height - .5);
});
figure.addEventListener('pointerleave', () => { target.x = target.y = 0; });

let draw = renderer(), visible = false, elapsed = 0, previous = null, handle = 0;
function paint() {
  if (draw) {
    canvas.hidden = false;
    draw(elapsed);
  }
}
function frame(now) {
  if (previous === null) previous = now;
  if (now - previous >= 1000/30) {
    const dt = Math.min(now - previous, 100);
    const ease = 1 - Math.exp(-dt / 250);
    lean.x += (target.x - lean.x) * ease;
    lean.y += (target.y - lean.y) * ease;
    elapsed = (elapsed + dt) % period;
    previous = now;
    paint();
  }
  handle = requestAnimationFrame(frame);
}
function sync() {
  cancelAnimationFrame(handle);
  previous = null;
  paint();
  if (draw && visible && motion.matches && !document.hidden) handle = requestAnimationFrame(frame);
}

function updateMotion() {
  if (!motion.matches) {
    elapsed = 0;
    lean.x = lean.y = target.x = target.y = 0;
  }
  sync();
}

canvas.addEventListener('webglcontextlost', event => {
  event.preventDefault();
  draw = null;
  canvas.hidden = true;
  sync();
});
canvas.addEventListener('webglcontextrestored', () => { draw = renderer(); sync(); });
if ('ResizeObserver' in window) new ResizeObserver(paint).observe(figure);
else window.addEventListener('resize', paint);
new MutationObserver(paint).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
if ('IntersectionObserver' in window) {
  new IntersectionObserver(([entry]) => {visible = entry.isIntersecting; sync();}).observe(figure);
} else visible = true;
if (motion.addEventListener) motion.addEventListener('change', updateMotion);
else motion.addListener(updateMotion);
document.addEventListener('visibilitychange', sync);
sync();
