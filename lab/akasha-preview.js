(() => {
const canvas=document.querySelector('#akasha-public-mesh'),ctx=canvas?.getContext('2d');if(!ctx)return;const wrap=canvas.parentElement;

const reduce=matchMedia('(prefers-reduced-motion: reduce)');
let w=1,h=1,dpr=1, frame=0,ticket=0, stopped=reduce.matches,visible=true,seed=0x2408baf9,pts=[], pointer=null,last=0;
const colors=['40,213,240','23,144,160','65,194,224','57,112,165'];
function rand(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296}
function init(){frame=0;pointer=null;delete wrap.dataset.stress;pts=Array.from({length:w<600?117:230},(_,i)=>{const x=rand()*w,y=rand()*h, a=rand()*Math.PI*2, s=.3+rand()*1.05;return {x,y,a,vx:s*Math.cos(a),vy:s*Math.sin(a),r:.65+rand()*2.3,c:i%4,trail:[],f:rand()}})}
const storageKey='plenum.akasha.field.v1';
let storage=true, fieldId='', lastSave=0;
const finite=x=>typeof x==='number'&&Number.isFinite(x);
const pair=(p,max)=>Array.isArray(p)&&p.length===2&&p.every(x=>finite(x)&&Math.abs(x)<=max);
function loadField(){
 try{
  const raw=sessionStorage.getItem(storageKey);
  if(!raw||raw.length>190000)return null;
  const v=JSON.parse(raw);
  if(!v||!/^[a-f0-9-]{36}$/.test(v.fieldId)||!Number.isSafeInteger(v.frame)||v.frame<0||v.frame>1e12||
     !Number.isInteger(v.seed)||v.seed<0||v.seed>0xffffffff||![v.w,v.h].every(x=>finite(x)&&x>=1&&x<=16384)||
     (v.pointer!==null&&!pair(v.pointer,16384))||!Array.isArray(v.pts)||v.pts.length<1||v.pts.length>440)return null;
  const keys=['x','y','a','vx','vy','r','f'];
  if(!v.pts.every(p=>p&&keys.every(k=>finite(p[k])&&Math.abs(p[k])<=16384)&&p.r>=0&&p.r<10&&Number.isInteger(p.c)&&p.c>=0&&p.c<colors.length&&
     Array.isArray(p.trail)&&p.trail.length<=12&&p.trail.every(t=>pair(t,16384))))return null;
  return v;
 }catch{return null;}
}
function mark(){canvas.dataset.fieldId=fieldId;canvas.dataset.fieldTick=String(frame);}
const quant=x=>Math.round(x*1000)/1000;
function saveField(){
 mark();
 if(!storage||!pts.length)return;
 try{sessionStorage.setItem(storageKey,JSON.stringify({fieldId,frame,seed,w,h,pointer:pointer?[pointer.x,pointer.y]:null,pts:pts.map(p=>({x:quant(p.x),y:quant(p.y),a:quant(p.a),vx:quant(p.vx),vy:quant(p.vy),r:quant(p.r),c:p.c,f:quant(p.f),trail:p.trail.slice(0,8).map(t=>t.map(quant))}))}));}
 catch{storage=false;}
}
function fit(scaleX,scaleY){
 for(const p of pts){p.x*=scaleX;p.y*=scaleY;p.vx*=scaleX;p.vy*=scaleY;p.trail=p.trail.map(t=>[t[0]*scaleX,t[1]*scaleY]);}
 if(pointer)pointer={x:pointer.x*scaleX,y:pointer.y*scaleY};
}
function resize(){
 const b=canvas.getBoundingClientRect();if(!b.width||!b.height)return;
 const first=!pts.length,v=first?loadField():null;
 const oldW=w,oldH=h;
 w=b.width;h=b.height;dpr=Math.min(2,devicePixelRatio||1);
 canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);ctx.setTransform(dpr,0,0,dpr,0,0);
 if(v){
  fieldId=v.fieldId;seed=v.seed;frame=v.frame;pts=v.pts;pointer=v.pointer?{x:v.pointer[0],y:v.pointer[1]}:null;
  fit(w/v.w,h/v.h);
  canvas.dataset.fieldRestored='true';
  frame++;if(!stopped){evolve();draw(true);}else draw(false);
  saveField();return;
 }
 if(first){
  fieldId=crypto.randomUUID();
  seed=crypto.getRandomValues(new Uint32Array(1))[0];
  init();frame=1;canvas.dataset.fieldRestored='false';
 }else fit(w/oldW,h/oldH);
 draw(false);saveField();
}
function dot(x,y,R,c,a){ctx.fillStyle='rgba('+c+','+a+')';ctx.beginPath();ctx.arc(x,y,R,0,Math.PI*2);ctx.fill()}
function drawLattice(){
 const sz=w<640?44:52;
 ctx.lineWidth=.55;ctx.strokeStyle='rgba(104,98,134,.2)';
 ctx.beginPath();
 function p(x,y){return [x*sz+Math.sin(x*11.7+y*7.2)*sz*.17,y*sz+Math.sin(x*8.5-y*12.1)*sz*.17]}
 for(let y=-1;y<=Math.ceil(h/sz);y++)for(let x=-1;x<=Math.ceil(w/sz);x++){
  const [a,b]=p(x,y),[c,d]=p(x+1,y),[e,f]=p(x,y+1);
  ctx.moveTo(a,b);ctx.lineTo(c,d);ctx.moveTo(a,b);ctx.lineTo(e,f);
  if((x+y)%2===0){const [g,h]=p(x+1,y+1);ctx.moveTo(a,b);ctx.lineTo(g,h);}
 }
 ctx.stroke();
}

function draw(evolve){
 ctx.fillStyle='#040505';ctx.fillRect(0,0,w,h);drawLattice();
 const grid=new Map(), cell=w<600?25:31;
 for(const p of pts){
   if(evolve){
    if(frame%2===0){p.trail.unshift([p.x,p.y]);if(p.trail.length>32)p.trail.pop();}
    if(pointer){const dx=pointer.x-p.x,dy=pointer.y-p.y,d=Math.hypot(dx,dy);if(d<Math.min(w*.55,340)&&d>1){const strength=.085*(1-d/Math.min(w*.55,340))+.009;p.vx=p.vx*.94+dx/d*strength;p.vy=p.vy*.94+dy/d*strength;if(d<14){p.vx+=dy*.003;p.vy-=dx*.003}}}
    else{p.vx=p.vx*.995+Math.cos(p.a)*.012;p.vy=p.vy*.995+Math.sin(p.a)*.012}
    p.x+=p.vx;p.y+=p.vy;
    if(p.x<0||p.x>w||p.y<0||p.y>h){p.x=(p.x+w)%w;p.y=(p.y+h)%h;p.trail=[];}
   }
   if(p.trail.length<5){const dx=p.vx||.28,dy=p.vy||.6;for(let j=20;j>0;j--){const k=j/20,t=6*j+12*p.f;dot(p.x-t*dx,p.y-t*dy,p.r*(.38+.36*(1-k)),colors[p.c],.07+.21*(1-k));}}
   else for(let j=p.trail.length-1;j>=0;j--){const k=j/p.trail.length;dot(p.trail[j][0],p.trail[j][1],p.r*(.32+.64*(1-k)),colors[p.c],.03+.37*(1-k));}
   const gx=Math.floor(p.x/cell),gy=Math.floor(p.y/cell),key=gx+','+gy;
   for(let dx=-1;dx<=1;dx++)for(let dy=-1;dy<=1;dy++)for(const q of grid.get((gx+dx)+','+(gy+dy))||[]){const dist=Math.hypot(p.x-q.x,p.y-q.y);if(dist<cell){ctx.lineWidth=.55;ctx.strokeStyle='rgba(131,63,214,'+(.26*(1-dist/cell))+')';ctx.beginPath();ctx.moveTo(p.x,p.y);ctx.lineTo(q.x,q.y);ctx.stroke();}}
   if(!grid.has(key))grid.set(key,[]);grid.get(key).push(p);
   dot(p.x,p.y,p.r,colors[p.c],.30+.55*p.f);
 }
 if(pointer){
  const radius=Math.min(w*.38,210),g=ctx.createRadialGradient(pointer.x,pointer.y,0,pointer.x,pointer.y,radius);g.addColorStop(0,'rgba(106,43,185,.21)');g.addColorStop(1,'rgba(106,43,185,0)');ctx.fillStyle=g;ctx.fillRect(pointer.x-radius,pointer.y-radius,2*radius,2*radius);
  for(const p of pts){const dx=p.x-pointer.x,dy=p.y-pointer.y,dist=Math.hypot(dx,dy);if(dist>radius||dist<3)continue;ctx.lineWidth=.75;ctx.strokeStyle='rgba(133,67,220,'+(.5*(1-dist/radius))+')';ctx.beginPath();ctx.moveTo(pointer.x,pointer.y);ctx.lineTo(p.x,p.y);ctx.stroke();
   for(let j=1;j<=14;j++){const q=j/14;const a=1-q;const bend=Math.sin(q*Math.PI)*.17;dot(pointer.x+q*dx-bend*dy,pointer.y+q*dy+bend*dx,Math.min(4.2,p.r*(1.45-q*.72)),colors[p.c],(.1+.49*a)*(1-dist/radius));}
  }dot(pointer.x,pointer.y,3,'192,133,253',.66);
 }
}
function emit(center){
 const cap=w<600?230:440,count=w<600?17:34;
 for(let i=0;i<count;i++){
  const a=rand()*Math.PI*2, duration=rand(), speed=.45+duration*1.1, x=center.x+(rand()-.5)*7,y=center.y+(rand()-.5)*7;
  if(pts.length>=cap)pts.shift();
  pts.push({x,y,a,vx:speed*Math.cos(a),vy:speed*Math.sin(a),r:.7+rand()*1.8,c:i%4,trail:[],f:rand()});
 }
 wrap.dataset.particles=String(pts.length);
}
function expel(center){
 const limit=Math.min(w*.33,175);
 for(const p of pts){
  const dx=p.x-center.x,dy=p.y-center.y,d=Math.hypot(dx,dy);
  if(d>1&&d<limit){const a=(1-d/limit)*1.8;p.vx+=dx/d*a;p.vy+=dy/d*a;}
 }
}

function evolve(){const phase=frame%280;if(phase===64){
  const groups=new Map(),step=Math.min(w,h)*.16;
  for(const p of pts){if(p.x<.13*w||p.x>.87*w||p.y<.13*h||p.y>.87*h)continue;const key=Math.floor(p.x/step)+','+Math.floor(p.y/step); const q=groups.get(key)||[0,0,0];q[0]++;q[1]+=p.x;q[2]+=p.y;groups.set(key,q)}
  const chosen=[...groups.values()].reduce((a,b)=>b[0]>a[0]?b:a,[0,0,0]);
  if(chosen[0]){pointer={x:chosen[1]/chosen[0],y:chosen[2]/chosen[0]};emit(pointer);wrap.dataset.stress='active'}
 }else if(phase===202){if(pointer)expel(pointer);pointer=null;delete wrap.dataset.stress}}
function tick(t){ticket=0;if(stopped||!visible||document.hidden)return;if(t-last>=28){last=t;frame++;evolve();draw(true);if(t-lastSave>=1800){lastSave=t;saveField();}}schedule()}
function schedule(){if(!ticket&&!stopped&&visible&&!document.hidden)ticket=requestAnimationFrame(tick)}
function motion(v){stopped=v;if(v&&ticket){cancelAnimationFrame(ticket);ticket=0}schedule()}


reduce.addEventListener('change',e=>motion(e.matches));
document.addEventListener('visibilitychange',()=>{if(document.hidden)saveField();else schedule();});
window.addEventListener('pagehide',saveField);
new ResizeObserver(resize).observe(canvas);
new IntersectionObserver(([e])=>{visible=e.isIntersecting;schedule()},{rootMargin:'160px'}).observe(canvas);
resize();motion(stopped);
})();
;(() => {
 const root=document.querySelector('#akasha-public'),catalogue=document.querySelector('#card-grid');
 if(!root||!catalogue)return;
 const status=root.querySelector('[data-preview-status]'),list=root.querySelector('[data-agent-list]');
 const lookup=root.querySelector('form'),match=root.querySelector('[data-agent-match]');
 const seen=new Set(),queue=[],presented=new Map();
 const encoder=new TextEncoder();
 const make=(tag,text)=>{const n=document.createElement(tag);n.textContent=text;return n;};
 function scan(){
  for(const card of catalogue.querySelectorAll('.row')){
   if(card.hidden)continue;
   const id=card.querySelector('[data-problem]')?.dataset.problem,link=card.querySelector('h2 a');
   if(!id||!/^[A-Za-z0-9_.-]{1,500}$/.test(id)||!link||seen.has(id))continue;
   const tags=Array.from(card.querySelectorAll('.chips button,.chips span')).map(n=>n.textContent.trim()).filter(Boolean).slice(0,7);
   const rank=card.querySelector('.rank')?.textContent.trim()||'';
   const reported=card.querySelector('.agent-count')?.dataset.reported;
   seen.add(id);queue.push({id,title:link.textContent.trim()||id,tags,rank,reported});
   if(seen.size>=100)break;
  }
 }
 function card(r,detail=false){
  const item=make('li',''),a=make('a',r.title);
  item.dataset.agentHash=r.hash;a.href='https://lefttosolve.com/p/'+encodeURIComponent(r.id);
  const heading=make('h4','');heading.append(a);item.append(heading);
  if(r.tags.length)item.append(make('p',r.tags.join(' · ')));
  if(r.rank)item.append(make('p',r.rank));
  if(/^[0-9]+$/.test(r.reported??''))item.append(make('p','Left to Solve agents: '+r.reported));
  item.append(make('p','AKASHA compute: not connected'));
  if(detail){
   const id=make('p',r.id);id.className='akasha-problem-id';
   item.append(id,make('p','Problem-agent hash'),make('code','#'+r.hash));
  }else{
   const badge=make('button','#'+r.hash.slice(0,12));badge.type='button';
   badge.setAttribute('aria-label','Open full problem-agent hash for '+r.title);
   badge.addEventListener('click',()=>{match.replaceChildren(card(r,true));match.closest('section').scrollIntoView({block:'nearest'});match.querySelector('a')?.focus({preventScroll:true});});
   item.append(badge);
  }
  return item;
 }
 let busy=false;
 async function stage(){
  if(busy||document.hidden||presented.size>=100)return;
  if(seen.size<100)scan();
  if(!queue.length)return;
  busy=true;
  try{
   const r=queue.shift();
   r.hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-384',encoder.encode('plenum.akasha.problem-agent/1\0'+r.id))),v=>v.toString(16).padStart(2,'0')).join('');
   presented.set(r.hash,r);list.prepend(card(r));
   if(list.childElementCount>5&&!list.lastElementChild.matches(':focus-within'))list.lastElementChild.remove();
   status.textContent=presented.size+' / 100 previewed · No sessions launched by this page';
  }catch{status.textContent='Hash preview unavailable in this browser.';clearInterval(timer);}
  finally{busy=false;}
  if(presented.size>=100)clearInterval(timer);
 }
 lookup.addEventListener('submit',e=>{
  e.preventDefault();const q=lookup.elements.namedItem('hash').value.trim().replace(/^#/,'').toLowerCase();
  const rows=/^[a-f0-9]{8,96}$/.test(q)?[...presented.values()].filter(r=>r.hash.startsWith(q)):[];
  match.replaceChildren();
  if(rows.length!==1){match.append(make('li',rows.length?'More than one match. Enter more of the hash.':'No previewed match. Enter at least 8 hex characters.'));return;}
  match.append(card(rows[0],true));
 });
 const timer=setInterval(stage,1000);
})()