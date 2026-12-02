import { knotMesh } from './orbit-shape.mjs?v=fold-1';

const figure = document.querySelector('.orbit');
const canvas = figure.querySelector('canvas');
const control = figure.querySelector('button');
const motion = matchMedia('(prefers-reduced-motion: no-preference)');
const gl = canvas.getContext('webgl2', {alpha: true, antialias: true, powerPreference: 'low-power'});

const vertex = `#version 300 es
layout(location=0) in vec3 parameter;
uniform float phase;
uniform float aspect;
uniform bool shadowPass;
out vec2 uv;
out vec3 point;
out vec3 shadowCoord;

mat2 rotation(float angle) {
  return mat2(cos(angle), sin(angle), -sin(angle), cos(angle));
}

void main() {
  float u = parameter.x, across = 2.0 * parameter.y - 1.0;
  // Sweep the logo's 8.9-unit arc around its 6.22-unit offset. A quarter turn
  // between lobes joins the four paths into one continuous, woven surface.
  float angle = 6.2831853*u;
  float orbit = 1.5707963*(u + parameter.z);
  vec2 radial = vec2(cos(angle),sin(angle));
  vec2 base = vec2(6.22,0.) + 8.9*radial;
  vec2 tangent = normalize(35.6*vec2(-radial.y,radial.x) - vec2(-base.y,base.x));
  vec2 outward = vec2(tangent.y,-tangent.x);
  float twist = .48 + 1.53*sin(angle-.46) + .22*sin(phase-orbit);
  float breadth = across*(2.8+.93*cos(angle-.74));
  vec2 section = outward*(breadth*cos(twist)+.60*across*across)
               + tangent*(1.48*across*sin(angle+.26));
  vec2 sweep = base+section;
  float curl = .51*smoothstep(3.,19.,length(sweep));
  vec2 xy = rotation(.16-orbit+curl)*sweep;
  float z = 2.85*sin(angle+.54) + breadth*sin(twist) + .98*across*across
          + .48*sin(phase-orbit);
  point = vec3(xy.x, -xy.y, z);
  point.xy = rotation(.105 + .075*sin(phase))*point.xy;
  point.yz = rotation(.29 + .13*sin(phase))*point.yz;
  point.xz = rotation(-.28 + .16*cos(phase))*point.xz;
  float distance = 90.0-point.z;
  gl_Position = vec4(point.xy*(90.0/19.2)/vec2(aspect,1.), -2.0*point.z, distance);
  vec3 lamp = normalize(vec3(-.46,.66,1.));
  vec3 right = normalize(cross(vec3(0.,1.,0.),lamp));
  vec3 up = cross(lamp,right);
  vec3 lampSpace = vec3(dot(right,point),dot(up,point),-dot(lamp,point))/23.;
  shadowCoord = lampSpace*.5+.5;
  if (shadowPass) gl_Position = vec4(lampSpace,1.);
  uv = parameter.xy;
}`;

const fragment = `#version 300 es
precision highp float;
in vec3 point;
in vec2 uv;
in vec3 shadowCoord;
uniform float lightTheme;
uniform bool shadowPass;
uniform highp sampler2DShadow shadowMap;
out vec4 color;

void main() {
  if (shadowPass) { color=vec4(0.); return; }
  vec3 normal = normalize(cross(dFdx(point),dFdy(point)));
  vec3 view = normalize(vec3(0.,0.,90.)-point);
  normal = faceforward(normal,-view,normal);
  float facing = abs(dot(normal,view));
  float ridge = 1.0-facing;
  float light = .5+.5*dot(normal,normalize(vec3(-.47,.76,.46)));
  float grazing = pow(ridge,2.4);
  float etch = uv.y*25.;
  float footprint = max(fwidth(etch),.001);
  float separation = abs(fract(etch+.5)-.5);
  float line = 1.-smoothstep(.145-footprint*.46,.145+footprint*.46,separation);
  line = mix(line,.29,smoothstep(.46,1.25,footprint));
  float margin = min(uv.y,1.-uv.y);
  float selvedge = 1.-smoothstep(.003,.003+fwidth(uv.y)*1.15,margin);
  // The opposite faces have distinct values. The continuous threads carry the light around a fold.
  float recto = gl_FrontFacing ? 1.0 : .65;
  float prismatic = clamp(.5+.5*normal.x-.2*normal.y,0.,1.);
  vec3 pearl = mix(vec3(.72,.85,.90),vec3(1.,.97,.85),prismatic);
  float window = pow(max(dot(reflect(-view,normal),normalize(vec3(-.29,.57,.77))),0.),9.);
  float sweep = .5+.5*cos(6.2831853*uv.x+.95+uv.y*1.6);
  float ground = recto*(.06+.37*light*light+.20*grazing+.38*window+.18*sweep*sweep);
  float filament = (.50+.53*light+.24*window)*(.82+.18*recto);
  float lit = 0.;
  for (int i=0; i<8; i++) {
    float a = float(i)*2.399963;
    vec2 offset = vec2(cos(a),sin(a))*sqrt((float(i)+.5)/8.)*.004;
    lit += .125*texture(shadowMap,vec3(shadowCoord.xy+offset,shadowCoord.z-.004));
  }
  vec3 night = mix(ground*pearl,pearl*filament,max(line,selvedge*.89))*mix(.52,1.,lit);
  vec3 paper = mix(vec3(.94,.94,.92)-vec3(ground*.66),
                   mix(vec3(.12,.17,.20),vec3(.28,.22,.16),prismatic),max(line,selvedge*.9));
  color = vec4(mix(night,paper*mix(.77,1.,lit),lightTheme),1.);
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
  const aspect = gl.getUniformLocation(program, 'aspect');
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
    const scale = Math.min(3, Math.max(1.5, devicePixelRatio || 1));
    const width = Math.max(1, Math.round(figure.clientWidth*scale));
    const height = Math.max(1, Math.round(figure.clientHeight*scale));
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
    }
    gl.uniform1f(phase, elapsed * 2 * Math.PI / 32000);
    gl.uniform1f(aspect, width / height);
    gl.uniform1f(theme, document.documentElement.dataset.theme === 'light' ? 1 : 0);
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
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.drawElements(gl.TRIANGLES, mesh.indices.length, gl.UNSIGNED_SHORT, 0);
  };
}

let draw = renderer(), visible = false, paused = false, elapsed = 0, previous = null, handle = 0;
function paint() {
  if (draw) {
    draw(elapsed);
    canvas.hidden = false;
    figure.classList.add('rendered');
  }
}
function frame(now) {
  if (previous === null) previous = now;
  if (now - previous >= 1000/30) {
    elapsed += now - previous;
    previous = now;
    paint();
  }
  handle = requestAnimationFrame(frame);
}
function sync() {
  cancelAnimationFrame(handle);
  previous = null;
  control.hidden = !draw || !motion.matches;
  if (!motion.matches) elapsed = 0;
  paint();
  if (draw && visible && !paused && motion.matches && !document.hidden) handle = requestAnimationFrame(frame);
}

canvas.addEventListener('webglcontextlost', event => {
  event.preventDefault();
  draw = null;
  canvas.hidden = true;
  figure.classList.remove('rendered');
  sync();
});
canvas.addEventListener('webglcontextrestored', () => { draw = renderer(); sync(); });
control.addEventListener('click', () => {
  paused = !paused;
  control.dataset.paused = String(paused);
  control.setAttribute('aria-label', paused ? 'Play animation' : 'Pause animation');
  sync();
});
new ResizeObserver(paint).observe(figure);
new MutationObserver(paint).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
new IntersectionObserver(([entry]) => {visible = entry.isIntersecting; sync();}).observe(figure);
motion.addEventListener('change', sync);
document.addEventListener('visibilitychange', sync);
sync();
