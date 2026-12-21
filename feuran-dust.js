// A screen-space particle field seeded from the browser's actual letterforms.
// The heading stays readable and selectable without the graphics layer.
function mountWordmark(title) {
const canvas = document.createElement('canvas');
canvas.setAttribute('aria-hidden', 'true');
const gl = canvas.getContext('webgl2', {
  alpha:true, premultipliedAlpha:true, antialias:false, depth:false, powerPreference:'low-power'
});
const vertex = `#version 300 es
precision highp float;
in vec4 seed;    // stroke location, texture, distance from the stroke
in vec4 drift;   // displacement, grain size, brightness
uniform vec2 view;
uniform float now, unit, dpr, daylight, impulse;
out vec4 ink;
out float flare;
void main(){
  float id = seed.z;
  float air = seed.w;
  float a = now * (.54 + fract(id*91.7)*.6) + 39.*id;
  vec2 p = seed.xy;
  vec2 uv = p/view;
  float wake = exp(-63.*pow(abs(uv.x - impulse),2.));
  // Two currents graze the strokes. The moving motes travel much farther
  // at the outside edge while the centres of the strokes hold their shape.
  float bend = sin(8.2*uv.x - 1.06*now + 2.*uv.y);
  p += drift.xy * (.85+.19*sin(a)+.43*wake) * unit;
  p.y -= wake*air*unit*(2.7 + 2.4*fract(47.*id));
  p += (vec2(cos(a),sin(a+.8)) * (.17 + 1.35*air) +
        vec2(.86, -.45)*air*bend*2.45) * unit;
  gl_Position = vec4((p/view*2.-1.)*vec2(1.,-1.),0.,1.);
  float wave = 6.28318*(1.16*uv.x + .18*uv.y - .128*now) + .5*bend;
  float warm = smoothstep(-.63,.74,sin(wave)+.46*(2.*fract(59.1*id)-1.));
  vec3 ice = mix(vec3(.56,.79,1.),vec3(.026,.17,.31),daylight);
  vec3 gold = mix(vec3(1.,.736,.39),vec3(.43,.20,.042),daylight);
  vec3 pearl = mix(vec3(1.,.98,.93),vec3(.018,.022,.043),daylight);
  float glint = pow(.5 + .5*sin(now*2.31+id*138.),10.);
  float shimmer = pow(.5 + .5*cos(wave+.38),6.) + wake;
  vec3 tone = mix(ice,gold,warm);
  tone = mix(tone,pearl,clamp(.16+.34*fract(id*139.2)+.69*glint+.32*shimmer,0.,1.));
  float diameter = (drift.z + .39*glint + .12*shimmer) * unit;
  flare = step(.9982,id)*pow(.5+.5*sin(2.03*now+10319.8*id),14.);
  gl_PointSize = max(1.65, dpr * (diameter + 13.*unit*flare));
  float coverage = min(1.,diameter*dpr/1.65);
  float alpha = drift.w * (.82+.38*glint+.19*shimmer) * coverage*coverage;
  ink = vec4(tone,min(1.,alpha));
}`;
const fragment = `#version 300 es
precision highp float;
in vec4 ink;
in float flare;
out vec4 color;
void main(){
  vec2 d = abs(gl_PointCoord*2.-1.);
  float r = dot(d,d);
  float core = pow(max(0.,1.-r),1.35);
  float ray = exp(-21.*min(d.x,d.y))*pow(max(0.,1.-r),2.);
  float grain = mix(core,exp(-24.*r)+ray*.86+exp(-5.*r)*.18,smoothstep(0.,.32,flare));
  float opacity = min(1.,grain*ink.a);
  color = vec4(ink.rgb*opacity,opacity);
}`;

function start() {
  const program = gl.createProgram();
  for (const [kind,source] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]) {
    const shader = gl.createShader(kind);
    gl.shaderSource(shader,source);
    gl.compileShader(shader);
    gl.attachShader(program,shader);
    gl.deleteShader(shader);
  }
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program,gl.LINK_STATUS)) return;
  gl.useProgram(program);
  gl.enable(gl.BLEND);
  gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);
  const buffer = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER,buffer);
  for (const [name,offset] of [['seed',0],['drift',16]]) {
    const attr = gl.getAttribLocation(program,name);
    gl.vertexAttribPointer(attr,4,gl.FLOAT,false,32,offset);
    gl.enableVertexAttribArray(attr);
  }
  const loc = key => gl.getUniformLocation(program,key);
  const time = loc('now'), day = loc('daylight'), impulse = loc('impulse');
  const still = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  let count = 0, frame = 0, inView = true, previous = 0, t = 0, pulse = -10;
  const root = document.documentElement;
  title.append(canvas);
  function paint() {
    if (!count || gl.isContextLost()) return;
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.uniform1f(day,root.dataset.theme==='light'?1:0);
    gl.uniform1f(time,t);
    gl.uniform1f(impulse,(t-pulse)*.82-.22);
    gl.drawArrays(gl.POINTS,0,count);
    if (!title.hasAttribute('data-dust')) title.dataset.dust = '';
  }
  function animate(stamp) {
    if (!inView || document.hidden || !title.isConnected || still.matches || gl.isContextLost()) return;
    frame = requestAnimationFrame(animate);
    if (previous && stamp-previous < 1000/50) return;
    t += previous ? Math.min(.065, (stamp-previous)/1000) : 0;
    previous = stamp;
    paint();
  }
  function resume() {
    cancelAnimationFrame(frame);
    previous = 0;
    if (!inView || document.hidden || !title.isConnected) return;
    paint();
    if (!still.matches) frame = requestAnimationFrame(animate);
  }
  function typeset() {
    const box = title.getBoundingClientRect();
    if (!box.width || !title.isConnected || gl.isContextLost()) return;
    const style = getComputedStyle(title);
    const em = parseFloat(style.fontSize), pad = .42*em;
    const width = box.width+2*pad, height = box.height+2*pad;
    const ratio = Math.min(3,Math.max(2,devicePixelRatio));
    canvas.width = Math.ceil(width*ratio);
    canvas.height = Math.ceil(height*ratio);
    gl.viewport(0,0,canvas.width,canvas.height);
    const unit = Math.max(.77,Math.min(1.17,(em/82)**.55));
    gl.uniform1f(loc('dpr'),ratio);
    gl.uniform1f(loc('unit'),unit);
    gl.uniform2f(loc('view'),width,height);
    const stencil = document.createElement('canvas');
    const scale = 3;
    const w=stencil.width=Math.ceil(width*scale), h=stencil.height=Math.ceil(height*scale);
    const ink=stencil.getContext('2d',{willReadFrequently:true});
    ink.scale(scale,scale);
    ink.font=style.fontWeight+' '+style.fontSize+' '+style.fontFamily;
    const metrics=ink.measureText('F');
    const baseline=pad+(box.height+(metrics.fontBoundingBoxAscent??em*.9)-(metrics.fontBoundingBoxDescent??em*.22))/2;
    const node=title.firstChild, range=document.createRange();
    for(let i=0;i<node.length;i++){
      range.setStart(node,i);
      range.setEnd(node,i+1);
      ink.fillText(node.data[i],pad+range.getBoundingClientRect().left-box.left,baseline);
    }
    const pixels=ink.getImageData(0,0,w,h).data;
    const inside = i => pixels[i*4+3]>120;
    const data=[];
    let seed=7211;
    const rnd=()=> (seed=seed*16807%2147483647)/2147483647;
    const put=(x,y,air,dx,dy,size,alpha)=>data.push(x,y,rnd(),air,dx,dy,size,alpha);
    // Fine grains of metal, rim scatter, then a few loose filaments.
    const rate = .38/(unit*unit);
    for(let j=2;j<h-2;j++)for(let i=2;i<w-2;i++){
      const k=j*w+i;
      if(!inside(k))continue;
      const edge=!inside(k-2)||!inside(k+2)||!inside(k-w*2)||!inside(k+w*2);
      const x=(i+rnd())/scale,y=(j+rnd())/scale;
      if(rnd()<rate){
        const radius=.58+1.02*rnd()**1.65;
        put(x,y,.02,(rnd()-.5)*.57,(rnd()-.5)*.57,radius,.61+.47*rnd());
      }
      if(edge&&rnd()<.51){
        const air=rnd()**3, angle=6.283*rnd();
        const scatter=.77+air*5;
        put(x,y,air,Math.cos(angle)*scatter,Math.sin(angle)*scatter,.48+.92*rnd(),.29+.62*rnd());
      }
      if(rnd()<.053){
        const air=.1+.9*rnd(), flight=air*air;
        put(x,y,air,flight*(6+11*rnd()),flight*(-11+7*Math.sin(x*.064)+8*(rnd()-.5)),.41+.83*rnd(),.28+.54*rnd());
      }
    }
    count=data.length/8;
    gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(data),gl.STATIC_DRAW);
    resume();
  }
  canvas.addEventListener('webglcontextlost',()=>{cancelAnimationFrame(frame);delete title.dataset.dust});
  // Echo a deliberate wing tap, never the initial appearance.
  document.querySelector('main button.feuran')?.addEventListener('click',()=>{
    if (!still.matches) pulse = t;
  });
  new ResizeObserver(typeset).observe(title);
  new IntersectionObserver(([entry])=>{inView=entry.isIntersecting;resume()}).observe(title);
  new MutationObserver(paint).observe(root,{attributes:true,attributeFilter:['data-theme']});
  still.addEventListener('change',resume);
  document.addEventListener('visibilitychange',resume);
}
if (gl) start();
}
for (const title of document.querySelectorAll('.feuran-name')) mountWordmark(title);
