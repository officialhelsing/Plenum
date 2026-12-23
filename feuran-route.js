import {makeField} from './feuran-field.js';
// Original FEURAN shader: shared 4D field and crossing dust currents, now crossing real documents.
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
    screen = mix(screen,sweep*.94,phaseIn);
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
    edge = mix(edge, 1.-smoothstep(.84,1.,max(abs(gl_Position.x),abs(gl_Position.y))), veil);
  }
  color = density * edge * metal * (grain.y * weight * weight * (1.60 + 1.15*spark + 3.7*pulse));
  // Smooth exposure through the crossing at the document handoff: no additive white spike.
  float seamPeak = 1.-smoothstep(.025,.19,abs(flightTime-.5));
  float seamCore = exp(-dot(gl_Position.xy,gl_Position.xy)*5.);
  color *= 1.-.46*seamPeak*seamCore;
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


const root=document.documentElement;
const key='plenum-feuran-route-v1';
const quiet=matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
const ease=(a,b,v)=>{const x=Math.max(0,Math.min(1,(v-a)/(b-a)));return x*x*(3-2*x)};
let running=false, field;
function marker(){try{const x=JSON.parse(sessionStorage.getItem(key)||'null');return x&&x.to===location.pathname&&Date.now()-x.at<12000?x:null}catch{return null}}
function clear(){document.querySelector('#feuran-route-native-off')?.remove();try{sessionStorage.removeItem(key);const u=new URL(location.href);if(u.searchParams.get('from')==='feuran'||u.searchParams.get('flight')==='v4'){u.searchParams.delete('from');u.searchParams.delete('flight');history.replaceState(history.state,'',u.href)}}catch{}delete root.dataset.feuranRoute}
function setup(){
 const c=document.createElement('canvas');c.className='feuran-route-overlay';c.setAttribute('aria-hidden','true');
 const gl=c.getContext('webgl2',{alpha:false,antialias:false,powerPreference:'low-power'});if(!gl)return null;
 const p=gl.createProgram();
 for(const [kind,src] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]){const sh=gl.createShader(kind);gl.shaderSource(sh,src);gl.compileShader(sh);if(!gl.getShaderParameter(sh,gl.COMPILE_STATUS))return null;gl.attachShader(p,sh);gl.deleteShader(sh)}
 gl.linkProgram(p);if(!gl.getProgramParameter(p,gl.LINK_STATUS))return null;gl.useProgram(p);
 field??=makeField();gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ARRAY_BUFFER,field,gl.STATIC_DRAW);
 for(const [name,offset] of [['point',0],['grain',16]]){const a=gl.getAttribLocation(p,name);gl.vertexAttribPointer(a,4,gl.FLOAT,false,32,offset);gl.enableVertexAttribArray(a)}
 gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE);gl.clearColor(0,0,0,1);
 const loc=name=>gl.getUniformLocation(p,name);
 const u={};for(const name of ['time','scale','response','fold','gaze','camera','arrival','dispersal','flightTime','portrait','turn','play'])u[name]=loc(name);
 function draw(progress,target){
  const w=innerWidth,h=innerHeight,density=Math.min(Math.max(1.35,devicePixelRatio||1),2130/Math.max(w,h));const cw=Math.round(w*density),ch=Math.round(h*density);
  if(c.width!==cw)c.width=cw;if(c.height!==ch)c.height=ch;gl.viewport(0,0,cw,ch);gl.clear(gl.COLOR_BUFFER_BIT);
  const dust=2*Math.min(progress,1-progress),loose=ease(0,1,dust);
  const box=target?.getBoundingClientRect();const side=Math.max(22,Math.min(box?.width||22,box?.height||22));
  const tw=box?.width||side,th=box?.height||side;
  const cx=box?(2*box.left+box.width)/w-1:0,cy=box?1-(2*box.top+box.height)/h:0;
  const time=progress*3.08;
  gl.uniform1f(u.time,time);gl.uniform1f(u.dispersal,dust);gl.uniform1f(u.flightTime,progress);gl.uniform1f(u.portrait,1-ease(.70,1.12,w/h));
  gl.uniform4f(u.camera,tw/w,th/h,cx,cy);gl.uniform1f(u.scale,density*(tw*(1-loose)+Math.sqrt(w*h)*.83*loose)/536);
  gl.uniform1f(u.arrival,-1);gl.uniform1f(u.fold,0);gl.uniform1f(u.response,-10);gl.uniform2f(u.gaze,0,0);gl.uniform3f(u.turn,.29*Math.sin(.48*time),.36*Math.sin(.31*time),.48*Math.sin(.23*time));gl.uniform3f(u.play,0,0,0);
  gl.drawArrays(gl.POINTS,0,field.length/8);
 }
 return {c,draw};
}
function targetForPage(){return document.querySelector('main .feuran')||document.querySelector('.feuran-link')}
function animation(surface,arriving,target,done){
 running=true;const {c,draw}=surface;const native=document.createElement('style');native.id='feuran-route-native-off';native.textContent='@view-transition{navigation:none}';document.head.append(native);c.style.opacity=arriving?'1':'0';document.body.append(c);
 root.dataset.feuranRoute=arriving?'playing':'leaving';
 const duration=1740;let previous,elapsed=0,raf,timer,finished=false;
 const finish=()=>{if(finished)return;finished=true;cancelAnimationFrame(raf);clearTimeout(timer);running=false;done();if(arriving)c.remove()};
 timer=setTimeout(finish,2900);
 c.addEventListener('webglcontextlost',finish,{once:true});
 function frame(now){if(finished)return;previous??=now;elapsed+=Math.min(42,Math.max(0,now-previous));previous=now;const x=Math.min(1,elapsed/duration);let p=arriving?.5+.5*x:.5*x;
   draw(p,target);c.style.opacity=String(arriving?1-ease(.68,1,x):ease(0,.27,x));
   if(x>=1)finish();else raf=requestAnimationFrame(frame)
 }
 // paint destination only once the initial black overlay is present.
 draw(arriving?.5:0,target);raf=requestAnimationFrame(frame);
 return finish;
}
function drawAtPeak(surface){try{surface.draw(.5,targetForPage())}catch{}}
function launch(link,event){
 if(running||quiet.matches||event.defaultPrevented||event.button!==0||event.metaKey||event.ctrlKey||event.altKey||event.shiftKey||link.target||link.download)return;
 const url=new URL(link.href);if(url.origin!==location.origin)return;
 let surface;try{surface=setup();if(!surface)return;sessionStorage.setItem(key,'null');sessionStorage.removeItem(key)}catch{return}
 event.preventDefault();event.stopImmediatePropagation();
 const navigate=()=>{surface.c.style.opacity='1';drawAtPeak(surface);try{sessionStorage.setItem(key,JSON.stringify({to:url.pathname,at:Date.now()}))}catch{}location.assign(url.href)};
 animation(surface,false,targetForPage()||link,navigate);
}
document.addEventListener('click',event=>{const link=event.target.closest?.('a.feuran-link,a.feuran-return');if(link)launch(link,event)},true);
const nextLink=document.querySelector("a.feuran-link,a.feuran-return");if(nextLink&&!navigator.connection?.saveData){const h=document.createElement("link");h.rel="prefetch";h.as="document";h.href=nextLink.href;document.head.append(h)}
const arrival=marker();
if(arrival&&!quiet.matches){
 try{const surface=setup();if(surface){sessionStorage.removeItem(key);animation(surface,true,targetForPage(),clear)}else clear()}catch{clear()}
}else clear();
window.addEventListener('pageshow',e=>{if(e.persisted){running=false;document.querySelector('.feuran-route-overlay')?.remove();clear()}});
