// A family of ribbons along the (3,4) torus knot. Every strand closes on
// itself after three circuits of the axis and four turns around the tube.
const vertex = '#version 300 es\n' + `
precision highp float;
uniform float time;
uniform vec2 tilt;
out vec3 position;
out vec2 weave;
out float phase;

vec2 turn(vec2 p, float a) {
  float c=cos(a), s=sin(a);
  return vec2(c*p.x-s*p.y, s*p.x+c*p.y);
}
void main(){
  int row=gl_InstanceID;
  float u=float((gl_VertexID%1538)/2)/768.*6.2831853;
  float side=float(row+(gl_VertexID%2))/20.-1.;
  float t=time*.21;
  float a=4.*u;
  float b=u*3.;
  float M=.46;
  float W=.18;
  float bend=.14;
  float roll=1.75;
  float pitch=.36;
  float offset=.49;
  float v=a+.11*sin(t);
  float crossAngle=v*roll + .65*sin(v-t) + side*.58+t*.68;
  float radial=.73+M*cos(v);
  float azimuth=b+bend*sin(v) + .1*sin(v+t);
  float depth=.51*sin(v);
  radial+=W*side*cos(crossAngle);
  depth+=W*side*sin(crossAngle);
  vec3 p=vec3(radial*cos(azimuth),radial*sin(azimuth),depth);
  p.yz=turn(p.yz,pitch+.29*sin(.67*t)+tilt.y);
  p.xz=turn(p.xz,-.18+.29*sin(t*.57)+tilt.x);
  p.xy=turn(p.xy,offset+.08*t);
  position=p;
  weave=vec2(u,side);
  phase=a;
  gl_Position=vec4(p.xy/1.49,-p.z*.4,1.-p.z*.112);
}
`;
const fragment = '#version 300 es\n' + `
precision highp float;
in vec3 position;
in vec2 weave;
in float phase;
uniform float time;
uniform bool light;
out vec4 color;
void main() {
  float t=weave.x;
  float s=weave.y;
  vec3 N=normalize(cross(dFdx(position),dFdy(position)));
  if(N.z<0.)N=-N;
  vec3 V=normalize(vec3(-position.xy*.16,1.));
  float face=abs(dot(N,V));
  float edge=pow(max(0.,1.-face),2.);
  vec3 reflected=reflect(-V,N);
  float x=reflected.x;
  float y=reflected.y;
  float hard=exp(-22.*abs(.66*x+.72*y+.09))+.55*exp(-14.*abs(.85*x-.5*y-.57));
  float soft=.62*exp(-4.2*abs(x-.36))+.48*exp(-3.3*abs(y+.07));
  float sideLight=.5+.5*cos(phase+1.2*s-time*.13);
  float metal=smoothstep(-.57,.76,s*.62+.7*x+.38*y-.27*sin(phase));
  vec3 silver=vec3(.56,.83,1.);
  vec3 gold=vec3(1.,.756,.47);
  vec3 hue=mix(silver,gold,metal);
  float f=(s+1.)*19.;
  float dw=max(.001,fwidth(f));
  float h=abs(fract(f+.5)-.5);
  float line=mix(1.-smoothstep(.043,.046+dw*.75,h),.29,smoothstep(.36,1.12,dw));
  float lit=pow(1.-min(1.,abs(s)),.45);
  float band=exp(-44.*(1.-abs(s)));
  float arc=pow(max(0.,cos(t*8.-time*.7+4.*s)),18.);
  float key=.34+.33*sideLight+soft+.7*edge;
  float depth=.74+.34*position.z;
  float energy=(.042+.12*lit+.78*line)*key+hard*(.19+.75*line)+.42*band+.08*arc;
  vec3 ink=depth*(hue*energy+vec3(.32,.49,.71)*edge*.46+vec3(.3,.32,.34)*hard);
  if(light) ink=1.-ink.bgr*vec3(.76,.84,.92);
  color=vec4(ink,1.);
}
`;

export function createWeave(canvas) {
  const gl=canvas.getContext('webgl2',{alpha:false,antialias:true,powerPreference:'low-power'});
  if(!gl)return;
  const program=gl.createProgram();
  for(const [type,source] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]){
    const shader=gl.createShader(type);
    gl.shaderSource(shader,source);
    gl.compileShader(shader);
    gl.attachShader(program,shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if(!gl.getProgramParameter(program,gl.LINK_STATUS))return;
  gl.useProgram(program);
  gl.enable(gl.DEPTH_TEST);
  const clock=gl.getUniformLocation(program,'time'), angle=gl.getUniformLocation(program,'tilt'), theme=gl.getUniformLocation(program,'light');
  return function paint(t,dx,dy,bright) {
    gl.viewport(0,0,canvas.width,canvas.height);
    const shade=bright?1:0;
    gl.clearColor(shade,shade,shade,1);
    gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);
    gl.uniform1i(theme,shade);
    gl.uniform1f(clock,t);
    gl.uniform2f(angle,dx,dy);
    gl.drawArraysInstanced(gl.TRIANGLE_STRIP,0,1538,40);
  };
}

// Mount on the mission page only. The first frame and the still use the same camera.
const canvas=document.querySelector('.mission-weave canvas');
if(canvas) {
  const host=canvas.parentElement, root=document.documentElement;
  const quiet=matchMedia('(prefers-reduced-motion: reduce)');
  const forced=matchMedia('(forced-colors: active)');
  let paint, frame=0, visible=false, time=0, last=0, dx=0, dy=0, x=0, y=0, unavailable=false;
  function resize(){
    const n=Math.min(1392,Math.ceil(host.clientWidth*Math.min(2.6,Math.max(2,devicePixelRatio))));
    if(n && canvas.width!==n)canvas.width=canvas.height=n;
  }
  const ready=()=>visible&&!document.hidden&&!quiet.matches&&!forced.matches&&!unavailable&&!root.hasAttribute('data-traverse');
  function tick(now){
    frame=0;
    if(!ready()){sync();return;}
    if(!paint){
      paint=createWeave(canvas);
      if(!paint){unavailable=true;return;}
      resize();
    }
    frame=requestAnimationFrame(tick);
    if(now-last<16)return;
    const dt=last?Math.min(.045,(now-last)*.001):0;
    last=now;
    time+=dt;
    const mix=1-Math.exp(-dt*4.5);
    x+=(dx-x)*mix; y+=(dy-y)*mix;
    paint(time,x,y,root.dataset.theme==='light');
    host.classList.add('live');
  }
  function sync(){
    if(!ready()){
      cancelAnimationFrame(frame);frame=last=0;
      if(quiet.matches||forced.matches||unavailable)host.classList.remove('live');
    }else if(!frame)frame=requestAnimationFrame(tick);
  }
  host.addEventListener('pointermove',e=>{
    if(e.pointerType!=='mouse')return;
    const box=host.getBoundingClientRect();
    dx=.4*((e.clientX-box.x)/box.width-.5);
    dy=.4*((e.clientY-box.y)/box.height-.5);
  });
  host.addEventListener('pointerleave',()=>{dx=dy=0});
  canvas.addEventListener('webglcontextlost',e=>{e.preventDefault();unavailable=true;sync();});
  canvas.addEventListener('webglcontextrestored',()=>{paint=null;unavailable=false;sync();});
  new ResizeObserver(resize).observe(host);
  new IntersectionObserver(([e])=>{visible=e.isIntersecting;sync()}).observe(host);
  quiet.addEventListener('change',sync);
  forced.addEventListener('change',sync);
  document.addEventListener('visibilitychange',sync);
  document.addEventListener('plenum-settled',sync);
  window.addEventListener('pageshow',sync);
}
