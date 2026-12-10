import { forms } from './forms.mjs';
const figure = document.querySelector('.math-form');
const canvas = figure.querySelector('canvas');
const still = figure.querySelector('img');
const home = figure.matches('a');
const motion = matchMedia('(prefers-reduced-motion:no-preference)');
const period = 48000;
const requested=forms.findIndex(f=>f.id===(home?new URLSearchParams(location.search).get('shape'):figure.dataset.form));
let current=Math.max(0,requested);

// An adjacent pair a,b of 24-cell vertices spans the regular hexagon
// (a,b,b-a,-a,-b,a-b). These 16 cycles partition the 96 edges.
// Each cycle shares a parameter grid with one strip on each surface.
const corners=[];
for(let a=0;a<4;a++) for(let b=a+1;b<4;b++) for(const x of [-1,1]) for(const y of [-1,1]){
  const p=[0,0,0,0];p[a]=x*Math.SQRT1_2;p[b]=y*Math.SQRT1_2;
  corners.push(p);
}
const rings = [[17, 2, 10, 18, 1, 9],
  [6, 3, 15, 5, 0, 12],
  [6, 11, 23, 5, 8, 20],
  [9, 23, 7, 10, 20, 4],
  [21, 19, 15, 22, 16, 12],
  [14, 3, 7, 13, 0, 4],
  [19, 3, 10, 16, 0, 9],
  [19, 23, 13, 16, 20, 14],
  [21, 11, 7, 22, 8, 4],
  [19, 11, 2, 16, 8, 1],
  [3, 11, 17, 0, 8, 18],
  [21, 17, 13, 22, 18, 14],
  [6, 2, 13, 5, 1, 14],
  [21, 6, 10, 22, 5, 9],
  [12, 17, 23, 15, 18, 20],
  [12, 2, 7, 15, 1, 4]];
const wireKinds=new Set([1,7,8,9]);
function framework(kind) {
  const points=[],links=[];
  if(kind===1) {
    for(const ring of rings) ring.forEach((a,k)=>links.push([a,ring[(k+1)%6]]));
    return {points:corners,links};
  }
  if(kind===7){
    for(let i=0;i<16;i++){
      points.push([1,2,4,8].map(bit=>(i&bit) ? .5 : -.5));
      for(const bit of [1,2,4,8])if(!(i&bit))links.push([i,i|bit]);
    }
  }else if(kind===8){
    for(let i=0;i<8;i++){
      points.push([0,1,2,3].map(k=>(i>>1)===k?(i%2?1:-1):0));
      for(let j=0;j<i;j++)if((j>>1)!==(i>>1))links.push([i,j]);
    }
  }else{
    const circle=(i,n)=>[Math.cos(i*2*Math.PI/n),Math.sin(i*2*Math.PI/n)];
    for(let a=0;a<5;a++)for(let b=0;b<6;b++){
      points.push([...circle(a,5),...circle(b,6)].map(x=>x*Math.SQRT1_2));
      links.push([6*a+b,6*a+(b+1)%6],[6*a+b,6*((a+1)%5)+b]);
    }
  }
  // Even vertex degrees allow a continuous walk along all the edges.
  const path=[0],tour=[];
  while(path.length){
    const here=path.at(-1),k=links.findIndex(edge=>edge.includes(here));
    if(k===-1)tour.push(path.pop());
    else path.push(links.splice(k,1)[0].find(i=>i!==here));
  }
  return {points,links:tour.slice(1).map((b,i)=>[tour[i],b])};
}
const meshCache=new Map();
function geometry(kind) {
  if(meshCache.has(kind))return meshCache.get(kind);
  const {points,links}=framework(kind);
  const verts=[],faces=[];
  function patch(n,m,id,a,b) {
    const offset=verts.length/11;
    for(let i=0;i<=n;i++)for(let j=0;j<=m;j++){
      verts.push(i/n,j/m,id,...a,...b);
      const p=offset+i*(m+1)+j;
      if(i&&j)faces.push(p-m-2,p-1,p,p-m-2,p,p-m-1);
    }
  }
  // Split each graph into the same 96 sections to keep its correspondence
  // with the surface grid independent of the original number of edges.
  links.forEach(([i,j],k)=>{
    const first=Math.round(96*k/links.length),last=Math.round(96*(k+1)/links.length);
    const at=n=>points[i].map((a,d)=>a+(points[j][d]-a)*(n-first)/(last-first));
    for(let n=first;n<last;n++)patch(30,16,n,at(n),at(n+1));
  });
  for(const a of points)patch(16,12,96,a,a);
  const mesh={vertices:new Float32Array(verts),indices:new Uint16Array(faces)};
  meshCache.set(kind,mesh);
  return mesh;
}

const vertex = `#version 300 es
layout(location=0) in vec3 param;
layout(location=1) in vec4 anchor;
layout(location=2) in vec4 endpt;
uniform vec3 angles;
uniform vec3 weight;
uniform vec2 tilt;
uniform float aspect;
uniform bool shadowPass;
out vec3 uv;
out vec3 point;
out vec3 normal;
out vec3 shadowCoord;
flat out float part;
const float tau=6.28318530718;
mat2 rot(float a){return mat2(cos(a),sin(a),-sin(a),cos(a));}
vec3 cell(vec4 q){
  float phase=angles.y;
  // Start in the Coxeter plane of F4. The first two coordinates give
  // two concentric regular dodecagons. The other two preserve depth.
  q=vec4(dot(q,vec4(.857813452,-.229850422,.229850422,.398112609)),
         dot(q,vec4(.229850422,.857813452,.398112609,-.229850422)),
         dot(q,vec4(-.325057584,-.325057584,.888073834,0.)),
         dot(q,vec4(.325057584,-.325057584,0.,-.888073834)));
  q.xw=rot(phase-.4*sin(phase))*q.xw;
  q.yz=rot(.65*sin(phase))*q.yz;
  q.zw=rot(.74*sin(phase*2.))*q.zw;
  q.xy=rot(.4*sin(phase))*q.xy;
  q.xz=rot(.28*(1.-cos(phase*2.)))*q.xz;
  return q.xyz;
}
vec3 hopf(float u,float v) {
    float phase=angles.x;
    // Each fixed b supplies one Hopf fiber. Both complex coordinates acquire
    // the same phase as u winds from 0 to 1. Project from the north pole of S³.
    float b=tau/3.*(part+.86*v)+.19;
    float a=tau*u;
    float lat=.66+.206*cos(3.*b+.5*sin(phase))+.042*sin(phase*2.+b);
    vec4 q=vec4(cos(lat)*cos(a),cos(lat)*sin(a),sin(lat)*cos(a+b),sin(lat)*sin(a+b));
    vec3 p=.351*q.xyz/(1.-q.w);
    p.xy=rot(phase-.14)*p.xy;
    p.yz=rot(.89+.38*cos(phase))*p.yz;
    p.xz=rot(.38+.46*sin(phase))*p.xz;
    return p;
}
vec3 veronese(float u,float v,float phase){
  // Express sqrt(3/2) (n nᵀ − I/3) in an orthonormal basis of traceless
  // symmetric 3×3 matrices, rotate in R⁵, then project onto three axes.
  float a=tau*u;
  float b=v*tau*.25;
  vec3 n=vec3(cos(a)*cos(b), sin(a)*cos(b),sin(b));
  vec3 p=sqrt(3.)*n.yzx*n.zxy;
  float w=.5*sqrt(3.)*(n.x*n.x-n.y*n.y);
  float h=.5*(3.*n.z*n.z-1.);
  vec2 pair=rot(.84+.56*sin(phase))*vec2(p.x,w);
  p.x=pair.x;w=pair.y;
  pair=rot(.42+phase)*vec2(p.y,h);p.y=pair.x;h=pair.y;
  pair=rot(-.9+.39*cos(2.*phase))*vec2(p.z,w);p.z=pair.x;
  pair=rot(.2+.7*sin(phase))*vec2(p.x,h);p.x=pair.x;
  p.xz=rot(.45+.56*cos(phase))*p.xz;
  p.xy=rot(-.23+phase)*p.xy;
  return p;
}
uniform highp ivec2 bodies;
uniform vec2 times;
uniform float progress;

vec2 cis(float t){return vec2(cos(t),sin(t));}
vec2 root(vec2 z){
  float m=length(z);
  return sqrt(max(vec2(0.),.5*vec2(m+z.x,m-z.x)))*vec2(1.,z.y<0.?-1.:1.);
}
vec3 sheet(int kind,float u,float w,float phase){
  float a=tau*u;
  float b=tau*w;
  vec2 A=cis(a),B=cis(b);
  vec4 q;
  float eye=2.6;
  if(kind==3){
    // Take the circular cross-section round the base with a half turn.
    q=vec4((.605+.33*A.x)*B,.33*A.y*cis(.5*b));
  }else if(kind==4){
    float t=.76+.46*(w-.5);
    q=vec4(cos(t)*cis(2.*a),sin(t)*cis(3.*a));
    eye=2.1;
  }else if(kind==5){
    q=.70710678*vec4(w*A,w*w*cis(2.*a));
  }else if(kind==6){
    float x=(w-.5)*2.4,y=(u-.5)*tau*2.4;
    q=vec4(.32*x,.074*y,.21*exp(x)*cis(y));
  }else if(kind==10){
    float s=(w-.5)*.74;
    q=vec4((.575+s*cos(.5*a))*A,s*sin(.5*a),.63*s*sin(1.5*a));
  }else if(kind==11){
    float l=(w-.5)*3.14159265;
    q=vec4(A,A*sin(l))*cos(l);
  }else if(kind==12){
    // Advancing a by π and b by π gives the same point. Cover it once.
    q=vec4(B.x*cis(1.5*a),B.y*cis(.5*a));
  }else if(kind==13){
    // The four square-root choices satisfy z^4+w^4=cos²(t)+sin²(t)=1.
    float branch=min(3.,floor(floor(param.z/6.)/4.));
    float x=.5*3.14159265*u, y=(4.*w-branch-.5)*1.8;
    vec2 z=root(vec2(cos(x)*cosh(y),-sin(x)*sinh(y)));
    vec2 h=root(vec2(sin(x)*cosh(y),cos(x)*sinh(y)));
    q=.63*vec4(mod(branch,2.)<.5?z:-z,branch<1.5?h:-h);
  }else{
    float t=2.*(w-.5);
    q=.364*vec4(exp(t)*A,exp(-t)*vec2(A.x,-A.y));
  }
  q.xw=rot(phase+.25*sin(2.*phase))*q.xw;
  q.yz=rot(.7+.54*sin(phase))*q.yz;
  q.zw=rot(.45*cos(phase))*q.zw;
  q.xy=rot(-.48+.37*sin(phase))*q.xy;
  q.xz=rot(.22+.47*cos(phase))*q.xz;
  return q.xyz*(sqrt(eye*eye-1.)/(eye-q.w));
}
vec3 sampleSurface(int kind,float u,float v,float w,float t){
  if(kind==0)return hopf(u,v);
  if(kind==2)return veronese(u,w,t);
  return sheet(kind,u,w,t);
}
vec3 skin(float u,float v,float w) {
  if(progress<=0.)return sampleSurface(bodies.x,u,v,w,times.x);
  if(progress>=1.)return sampleSurface(bodies.y,u,v,w,times.y);
  return mix(sampleSurface(bodies.x,u,v,w,times.x),sampleSurface(bodies.y,u,v,w,times.y),progress);
}
void main(){
  float lane=floor(param.z/6.);
  bool node=param.z==96.;
  float u=(mod(param.z,6.)+param.x)/6.;
  float v=param.y;
  part=lane<5.?0.:lane<11.?1.:2.;
  float row=lane-(part==0.?0.:part==1.?5.:11.);
  float count=part==1.?6.:5.;
  float cellMix=weight.y;
  float curl=smoothstep(.07,.99,cellMix);
  float across=mix(v,.5,curl);
  float local=(row+across)/count;
  float global=(lane+across)/16.;
  uv=vec3(u,local,global);
  vec3 position=vec3(0.),axis=vec3(0.);
  if(!node && cellMix<1.){
    position=skin(u,local,global);
    vec3 tu=skin(u+.00025,local,global)-skin(u-.00025,local,global);
    vec3 tv=skin(u,local+.0004,global+.0004*count/16.)-skin(u,local-.0004,global-.0004*count/16.);
    axis=normalize(cross(tu,tv)+vec3(0.,0.,1e-9));
  }
  if(node) {
    part=3.;
    float lat=(v-.5)*tau*.5;
    normal=vec3(cos(tau*param.x)*cos(lat),sin(tau*param.x)*cos(lat),sin(lat));
    point=cell(anchor)+.026*smoothstep(.89,1.,cellMix)*normal;
  } else if(cellMix>0.){
    vec3 a=cell(anchor),b=cell(endpt);
    vec3 t=normalize(b-a);
    vec3 s=normalize(cross(t,abs(t.z)>.98?vec3(0,1,0):vec3(0,0,1)));
    vec3 radial=cos(tau*v)*s+sin(tau*v)*cross(t,s);
    // Let the ribbons roll into narrow threads as the arcs straighten.
    point=mix(position,mix(a,b,param.x),cellMix)+.0062*curl*radial;
    normal=normalize(mix(axis,radial,smoothstep(.45,.94,cellMix)));
  } else {
    point=position;
    normal=axis;
  }
  vec3 pitchAngles=vec3(-.19+.14*sin(2.*angles.x),.13*sin(2.*angles.y),-.19+.14*sin(2.*angles.z));
  vec3 yawAngles=vec3(.16+.17*cos(angles.x),.11*sin(angles.y),.16+.17*cos(angles.z));
  mat2 pitch=rot(dot(weight,pitchAngles)+tilt.y);
  mat2 yaw=rot(dot(weight,yawAngles)-tilt.x);
  point.yz=pitch*point.yz;point.xz=yaw*point.xz;
  normal.yz=pitch*normal.yz;normal.xz=yaw*normal.xz;
  // Compensate gently for the smaller silhouette between unlike surfaces.
  float stretch=4.*progress*(1.-progress);
  point*=1.+.17*stretch*(1.-smoothstep(.64,1.,length(point)));
  float d=6.-(1.-cellMix)*point.z;
  gl_Position=vec4(point.xy*5.25/vec2(max(aspect,1.),max(1./aspect,1.)),-2.*point.z,d);
  vec3 lamp=normalize(vec3(-.46,.66,1.));
  vec3 right=normalize(cross(vec3(0.,1.,0.),lamp));
  vec3 up=cross(lamp,right);
  vec3 lightSpace=vec3(dot(right,point),dot(up,point),-dot(lamp,point))/1.45;
  shadowCoord=lightSpace*.5+.5;
  if(shadowPass)gl_Position=vec4(lightSpace,1.);
}`;



const fragment = `#version 300 es
precision highp float;
in vec3 point;
in vec3 normal;
in vec3 uv;
flat in float part;
in vec3 shadowCoord;
uniform vec3 angles;
uniform vec3 weight;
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
  float phase=dot(weight,angles);
  vec3 N = normalize(normal);
  vec3 V = normalize(vec3(0.,0.,6.) - point);
  N = faceforward(N,-V,N);
  vec3 R = reflect(-V,N);
  float rimlight = pow(1.-clamp(abs(dot(N,V)),0.,1.),2.);
  float latitude = dot(R,normalize(vec3(-.4,.85,.15)))+.23*point.y;
  float mainLight = falloff(latitude-.4,.35);
  float stripLight = falloff(latitude-.52,.065)+.7*falloff(dot(R,normalize(vec3(.85,.4,-.5)))+.6,.055);
  float side = falloff(R.x+.4,.3);
  float shade = clamp(.6+.43*point.z,.16,1.);
  float lit=0.;
  for(int i=0;i<6;i++){
    float a=float(i)*2.399963;
    vec2 offset=vec2(cos(a),sin(a))*sqrt((float(i)+.5)/6.)*.009;
    lit+=texture(shadowMap,vec3(shadowCoord.xy+offset,shadowCoord.z-.0035))/6.;
  }
  float shadow=mix(.38,1.,lit);
  float shine=.25+.76*mainLight+.46*side+.64*rimlight;
  vec3 ice=vec3(.53,.82,.96),pearl=vec3(1.,.945,.825);
  vec3 tone=mix(ice,pearl,.5+.5*sin(3.*point.y+2.*point.z+phase));
  vec3 col,ink=vec3(0.);
  if(weight.x>0.){
    float line=stripe(uv.y*fibers*1.42,.093);
    float seam=1.-smoothstep(.001,.004+fwidth(uv.y),min(uv.y,1.-uv.y));
    float filigree=stripe(uv.y*fibers*2.84,.052);
    float flow=falloff(sin(uv.x*6.283185-phase*2.+part*1.4),.29);
    float intensity=.082+.19*shine+line*(.37+.56*shine)+.1*filigree+.49*seam+.09*flow;
    col=(tone*intensity+vec3(.17*stripLight+.13*seam))*shadow*mix(.7,1.,shade);
    if(lightTheme>.5) col=vec3(.105,.155,.18)+.84*col;
    ink+=col*weight.x;
  }
  if(weight.y>0.){
    float wave=falloff(sin(3.2*point.x+2.*point.y-2.*phase),.21);
    vec3 glass=mix(vec3(.45,.69,.87),vec3(.94,.975,1.),shade);
    float cap=step(2.5,part);
    float glint=pow(max(0.,dot(R,normalize(vec3(.2,.76,.9)))),9.);
    float energy=.36+.5*mainLight+.32*stripLight+.24*rimlight+.19*wave+.5*glint;
    col=mix(glass,pearl,cap*.73)*energy*(.48+.78*shade)*mix(.72,1.,lit)+.21*cap;
    if(lightTheme>.5)col=mix(vec3(.32,.44,.5),vec3(.043,.083,.114),shade)+.16*glint;
    ink+=col*weight.y;
  }
  if(weight.z>0.){
    float grid=stripe(uv.z*fibers*2.5,.11);
    float silk=stripe(uv.x*fibers*4.,.052);
    float glint=falloff(sin(6.*N.x+4.*N.y+phase),.32);
    vec3 opal=mix(vec3(.45,.68,.85),vec3(.94,.85,.72),.5+.5*sin(2.9*R.x+2.7*N.z+1.8*point.z));
    float bands=.09+.24*shine+.4*grid*(.45+shine)+.10*silk+.19*glint+.23*stripLight+.48*rimlight;
    col=(opal*bands+vec3(.14*stripLight+.065*shine))*shadow*(.73+.27*shade);
    if(lightTheme>.5)col=.87*col+vec3(.065,.08,.098);
    ink+=col*weight.z;
  }
  color=vec4(ink,1.);
}`;


async function renderer() {
  const gl = canvas.getContext('webgl2', {alpha:false,antialias:true,powerPreference:'low-power'});
  if (!gl) return null;
  const program = gl.createProgram();
  for (const [type, source] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]]) {
    const shader = gl.createShader(type);
    gl.shaderSource(shader, source);
    gl.compileShader(shader);
    gl.attachShader(program, shader);
    gl.deleteShader(shader);
  }
  const parallel = gl.getExtension('KHR_parallel_shader_compile');
  gl.linkProgram(program);
  // Keep the still visible while the GPU links.
  if (parallel) {
    while (!gl.isContextLost() && !gl.getProgramParameter(program, parallel.COMPLETION_STATUS_KHR)) {
      await new Promise(requestAnimationFrame);
    }
  }
  if (gl.isContextLost()) return null;
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) { console.warn(gl.getProgramInfoLog(program));return null; }
  gl.useProgram(program);
  let mesh,previousGraph=-1;
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());

  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0,3,gl.FLOAT,false,44,0);
  gl.enableVertexAttribArray(1);
  gl.vertexAttribPointer(1,4,gl.FLOAT,false,44,12);
  gl.enableVertexAttribArray(2);
  gl.vertexAttribPointer(2,4,gl.FLOAT,false,44,28);

  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,gl.createBuffer());


  gl.enable(gl.DEPTH_TEST);
  const ids=gl.getUniformLocation(program,'bodies');
  const timesLocation=gl.getUniformLocation(program,'times');
  const morphLocation=gl.getUniformLocation(program,'progress');
  const phases=gl.getUniformLocation(program,'angles');
  const mixWeights=gl.getUniformLocation(program,'weight');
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
  return () => {
    const w = figure.clientWidth, h = figure.clientHeight;
    if (!w || !h) return;
    // Keep the weave legible in CSS pixels, independent of display density.
    // Cap the backing store on high-DPI phones and large monitors.
    const scale = Math.min(2.5, Math.max(1.85, devicePixelRatio || 1), Math.sqrt(1400000/(w*h)));
    const width = Math.max(1, Math.round(w*scale));
    const height = Math.max(1, Math.round(h*scale));
    if (canvas.width !== width || canvas.height !== height) {
      canvas.width = width;
      canvas.height = height;
    }
    if(previousGraph!==graph){
      mesh=geometry(graph);
      gl.bufferData(gl.ARRAY_BUFFER,mesh.vertices,gl.STATIC_DRAW);
      gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,mesh.indices,gl.STATIC_DRAW);
      previousGraph=graph;
    }
    gl.uniform2iv(ids,bodies);
    gl.uniform2fv(timesLocation,times);
    gl.uniform1f(morphLocation,progress);
    gl.uniform3fv(phases,angles);
    gl.uniform3fv(mixWeights,weights);
    gl.uniform2f(tilt, lean.x, lean.y);
    gl.uniform1f(aspect, width / height);
    gl.uniform1f(fibers, Math.max(13, Math.min(30, Math.round(Math.min(w,h)/18))));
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

// Fisher–Yates without replacement. Separate wireframes with at least one
// surface so that each wire network can unfold into a continuous sheet.
const hold=10000, change=6000, step=hold+change;
function shuffle(first,previous=-1) {
  const pool=forms.map((_,i)=>i).filter(i=>i!==first);
  const incompatible=(a,b)=>a===b||(wireKinds.has(a)&&wireKinds.has(b));
  let order;
  do{
    for(let i=pool.length-1;i>0;--i){
      const j=Math.floor(Math.random()*(i+1));
      [pool[i],pool[j]]=[pool[j],pool[i]];
    }
    order=first>=0?[first,...pool]:pool.slice();
  }while(order.some((v,i)=>incompatible(i?order[i-1]:previous,v)));
  return order;
}
const weights=new Float32Array(3),angles=new Float32Array(3);
const bodies=new Int32Array(2),times=new Float32Array(2);
// Initial camera angles keep the folds and edge networks legible on first paint.
const offsets=[3.28,0,0,2.87,.81,1.58,2.29,0,.08,4.73,2.86,5.43,1.45,2.52,.29];
let order=home?shuffle(requested):[current], upcoming=[], pressed=false;
let graph=1,progress=0;
function select(index) {
  current=index;
  const {id,name}=forms[current];
  figure.dataset.form=id;
  if(home) {
    figure.href=id+'.html';
    figure.setAttribute('aria-label','Learn about '+name);
  }
  updateStill();
}
function updateStill(){
  const scheme=document.documentElement.dataset.theme==='light'?'light':'dark';
  const url='forms/'+forms[current].id+'-'+scheme+'.webp';
  if(still.getAttribute('src')!==url)still.src=url;
}
function pose(t){
  const a=order[0];
  if(home&&order.length===1&&!upcoming.length)upcoming=shuffle(-1,a);
  const b=home?(order[1]??upcoming[0]):a;
  const x=home?Math.max(0,Math.min(1,(t-hold)/change)):0;
  const blend=x*x*x*(10+x*(6*x-15));
  const ta=offsets[a]+t*2*Math.PI/period;
  const tb=offsets[b]+(t-step)*2*Math.PI/period;
  const fromWire=wireKinds.has(a),toWire=wireKinds.has(b);
  const material=i=>i===0?0:wireKinds.has(i)?1:2;
  weights.fill(0);
  angles.fill(0);
  weights[material(a)]+=1-blend;
  weights[material(b)]+=blend;
  angles[material(a)]=ta;
  if(material(a)===material(b))angles[material(a)]=ta+(tb-ta)*blend;
  else angles[material(b)]=tb;
  if(fromWire||toWire)graph=fromWire?a:b;
  bodies[0]=fromWire?b:a;
  bodies[1]=toWire?a:b;
  times[0]=fromWire?tb:ta;
  times[1]=toWire?ta:tb;
  progress=fromWire||toWire?0:blend;
  const dominant=x<.5?a:b;
  if(current!==dominant)select(dominant);
}
select(order[0]);
if(home){
  figure.addEventListener('pointerdown',()=>{pressed=true;});
  const release=()=>{pressed=false;};
  for(const event of ['pointerup','pointercancel','blur'])window.addEventListener(event,release);
  figure.addEventListener('keydown',event=>{
    if(event.key!=='ArrowLeft'&&event.key!=='ArrowRight')return;
    event.preventDefault();
    order=shuffle((current+(event.key==='ArrowRight'?1:-1)+forms.length)%forms.length);
    upcoming=[];
    elapsed=0;
    sync();
  });
}

let draw = null, visible = false, elapsed = 0, previous = null, handle = 0;
function paint() {
  pose(elapsed);
  if (draw) {
    canvas.hidden = false;
    draw();
  }
}
function frame(now) {
  if (previous === null) previous = now;
  if (now - previous >= 1000/30) {
    const dt = Math.min(now - previous, 350);
    const ease = 1 - Math.exp(-dt / 250);
    lean.x += (target.x - lean.x) * ease;
    lean.y += (target.y - lean.y) * ease;
    if(!pressed){
      elapsed+=dt;
      if(home&&elapsed>=step){
        elapsed-=step;
        order.shift();
        if(!order.length){order=upcoming;upcoming=[];}
      }else if(!home)elapsed%=period;
    }
    previous = now;
    paint();
  }
  handle = requestAnimationFrame(frame);
}
// A context-free browser still gets the full shuffled collection.
let stillTimer;
function nextStill(){
  if(pressed){stillTimer=setTimeout(nextStill,400);return;}
  order.shift();
  if(!order.length){order=upcoming;upcoming=[];}
  elapsed=0;
  sync();
}
function sync() {
  cancelAnimationFrame(handle);
  previous = null;
  paint();
  clearTimeout(stillTimer);
  if(!visible||!motion.matches||document.hidden)return;
  if(draw)handle=requestAnimationFrame(frame);
  else if(home)stillTimer=setTimeout(nextStill,step);
}

function updateMotion() {
  if (!motion.matches) {
    order=home?shuffle(current):[current];upcoming=[];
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
async function prepareRenderer() {
  draw = await renderer();
  sync();
}
canvas.addEventListener('webglcontextrestored', prepareRenderer);
// Paint the page and its working figure link before starting WebGL.
requestAnimationFrame(() => {
  if ('requestIdleCallback' in window) window.requestIdleCallback(prepareRenderer, {timeout: 350});
  else setTimeout(prepareRenderer, 0);
});
if ('ResizeObserver' in window) new ResizeObserver(paint).observe(figure);
else window.addEventListener('resize', paint);
new MutationObserver(()=>{updateStill();paint();}).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
if ('IntersectionObserver' in window) {
  new IntersectionObserver(([entry]) => {visible = entry.isIntersecting; sync();}).observe(figure);
} else visible = true;
if (motion.addEventListener) motion.addEventListener('change', updateMotion);
else motion.addListener(updateMotion);
document.addEventListener('visibilitychange', sync);
sync();
