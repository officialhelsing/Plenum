import { knotMesh } from './orbit-shape.mjs';

const figure = document.querySelector('.orbit');
const canvas = figure.querySelector('canvas');
const control = figure.querySelector('button');
const motion = matchMedia('(prefers-reduced-motion: no-preference)');
const gl = canvas.getContext('webgl2',{alpha:true, antialias:true, powerPreference:'low-power'});

const vertex = `#version 300 es
in vec3 position;
in vec3 normal;
in vec2 uv;
out vec3 vNormal;
out vec3 vPosition;
out vec2 vUv;
uniform vec3 angles;
uniform float aspect;
mat2 rotation(float a) { return mat2(cos(a),sin(a),-sin(a),cos(a)); }
vec3 pose(vec3 p) {
  p.xy=rotation(angles.z)*p.xy;
  p.yz=rotation(angles.x)*p.yz;
  p.xz=rotation(angles.y)*p.xz;
  return p;
}
void main(){
  vec3 p=pose(position);
  float distance=76.0-p.z;
  vec2 clip=p.xy*(76.0/17.8)/vec2(aspect,1.0);
  gl_Position=vec4(clip,-p.z*2.0,distance);
  vPosition=p; vNormal=pose(normal); vUv=uv;
}`;
const fragment = `#version 300 es
precision highp float;
in vec3 vNormal;
in vec3 vPosition;
in vec2 vUv;
uniform float lightTheme;
out vec4 color;
void main(){
  vec3 n=normalize(vNormal);
  vec3 eye=normalize(vec3(0.,0.,76.)-vPosition);
  vec3 reflection=reflect(-eye,n);
  float key=max(dot(n,normalize(vec3(-.47,.68,.56))),0.);
  float rim=pow(1.-max(dot(n,eye),0.),2.4);
  float top=exp(-pow((reflection.y-.56)/.19,2.))*smoothstep(-.2,.35,reflection.z+.6);
  float side=exp(-pow((reflection.x+.72)/.16,2.));
  float soft=pow(max(dot(reflection,normalize(vec3(.55,-.35,.76))),0.),6.);
  float groove=vUv.y*18.;
  float engraving=cos(groove*6.283185)*exp(-8.*pow(fwidth(groove),2.));
  float body=.23+.28*key+.1*rim+.35*top+.26*side+.18*soft+.048*engraving;
  body*=.94+.06*sin(vUv.x*3.14159);
  body=mix(body,body*.83,lightTheme);
  color=vec4(vec3(body)*vec3(.99,1.,1.005),1.);
}`;

function renderer() {
  if (!gl) return null;
  const program=gl.createProgram();
  for (const [type, source] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]) {
    const shader=gl.createShader(type);
    gl.shaderSource(shader,source); gl.compileShader(shader);
    if (!gl.getShaderParameter(shader,gl.COMPILE_STATUS)) return null;
    gl.attachShader(program,shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program,gl.LINK_STATUS)) return null;
  gl.useProgram(program);
  const {vertices,indices}=knotMesh();
  const buffer=gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
  gl.bufferData(gl.ARRAY_BUFFER,vertices,gl.STATIC_DRAW);
  for (const [name,length,offset] of [['position',3,0],['normal',3,12],['uv',2,24]]) {
    const attribute=gl.getAttribLocation(program,name);
    gl.enableVertexAttribArray(attribute);
    gl.vertexAttribPointer(attribute,length,gl.FLOAT,false,32,offset);
  }
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());
  gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,indices,gl.STATIC_DRAW);
  gl.enable(gl.DEPTH_TEST);
  const angles=gl.getUniformLocation(program,'angles'), aspect=gl.getUniformLocation(program,'aspect'), theme=gl.getUniformLocation(program,'lightTheme');
  return phase => {
    const scale=Math.min(3,Math.max(1.5,devicePixelRatio || 1));
    const width=Math.max(1,Math.round(figure.clientWidth*scale)), height=Math.max(1,Math.round(figure.clientHeight*scale));
    if (canvas.width!==width || canvas.height!==height) {canvas.width=width;canvas.height=height;}
    gl.viewport(0,0,width,height);
    gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
    gl.uniform1f(aspect,width/height);
    gl.uniform1f(theme,document.documentElement.dataset.theme==='light'?1:0);
    gl.uniform3f(angles,.24+.23*Math.cos(phase),.47*Math.sin(phase+.25),.16*Math.sin(phase)-phase);
    gl.drawElements(gl.TRIANGLES,indices.length,gl.UNSIGNED_SHORT,0);
  };
}

let draw=renderer();
let visible=false, paused=false, elapsed=0, previous=null, handle=0;
function paint(){
  const phase=elapsed/44000*2*Math.PI;
  if (draw) {
    draw(phase);
    canvas.hidden=false;
    figure.classList.add('rendered');
  } else {
    figure.querySelector('.orbit-art').style.transform='perspective(600px) rotateY('+(.35*Math.sin(phase))+'rad) rotate('+(-phase)+'rad)';
  }
}
function frame(now){
  if(previous===null)previous=now;
  if(now-previous>=1000/30){elapsed+=now-previous;previous=now;paint();}
  handle=requestAnimationFrame(frame);
}
function sync(){
  cancelAnimationFrame(handle);previous=null;
  control.hidden=!motion.matches;
  if(!motion.matches)elapsed=0;
  paint();
  if(visible && !paused && motion.matches && !document.hidden)handle=requestAnimationFrame(frame);
}
canvas.addEventListener('webglcontextlost',event=>{event.preventDefault();draw=null;canvas.hidden=true;figure.classList.remove('rendered');sync();});
canvas.addEventListener('webglcontextrestored',()=>{draw=renderer();sync();});
control.addEventListener('click',()=>{
  paused=!paused;control.dataset.paused=String(paused);
  control.setAttribute('aria-label',paused?'Play animation':'Pause animation');sync();
});
new ResizeObserver(paint).observe(figure);
new MutationObserver(paint).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
new IntersectionObserver(([entry])=>{visible=entry.isIntersecting;sync();}).observe(figure);
motion.addEventListener('change',sync);
document.addEventListener('visibilitychange',sync);
sync();
