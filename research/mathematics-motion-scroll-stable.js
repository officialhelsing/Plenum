import {pairCounts,deletionSet,filters,filterPrimes} from './paper-diagrams.js';
const section=document.querySelector('#mathematics-motion');
if(section){
const fig=section.querySelector('.motion-exhibit'),canvas=fig.querySelector('canvas'),ctx=canvas.getContext('2d');
const deck=[
 {id:'two-forbidden-words',title:'The eleventh letter',status:'Counting example · open conjecture',description:'Two choices of forbidden binary words each leave 354 admissible strings of length ten. Add one bit and the counts split: 608 for one pair, 609 for the other. The example exhibits a difference of one; the general last-discrepancy conjecture remains open.',alt:'Two arrays of binary strings, equal at length ten and differing by one at length eleven'},
 {id:'projective-simplex',title:'Eight requests, fourteen columns',status:'Proved result · binary example',description:'Ask for 001 eight times. Two columns serve it directly. Six disjoint pairs each add up to 001 in binary arithmetic without carries. The doubled projective simplex construction achieves the minimum code length for the stated batch-code problem.',alt:'Two single columns and six separate pairs with each binary sum equal to 001'},
 {id:'five-point-deletion-counts',title:'What disappears when one point is removed?',status:'Proved result · modulo-nine example',description:'Take the residues 0, 1, 3, 4 and 7 modulo nine. Removing 0 erases the unique pair sum 3 while the other previously present sums remain. The paper establishes a deletion-count determination theorem for odd moduli and an obstruction for even moduli.',alt:'Before and after pair-sum histograms, showing the disappearance of sum 3'},
 {id:'minimal-prime-filters',title:'Eight paths to the sharp cutoff',status:'Proved classification · prime 76,441',description:'A prime shifted cofactor raises the least search modulus from 16 to 660. No single prime-divisor test suffices. These eight inclusion-minimal sets of tests are exactly the classified filters that force the full jump.',alt:'A matrix of the eight minimal sets, with columns corresponding to the tested prime divisors'}
];
const reduced=matchMedia('(prefers-reduced-motion: reduce)'),tau=Math.PI*2;
let idx=0,visible=false,elapsed=0,last=0,raf=0,changing=false,swapTimer=0,w=0,h=0,ratio=1;
const clamp=x=>Math.max(0,Math.min(1,x)),ease=x=>{x=clamp(x);return x*x*(3-2*x)};
function getInk(){return getComputedStyle(section).color || '#f2f2ed'}
let ink=getInk();
function txt(x,y,s,size=20,alpha=1){ctx.globalAlpha=alpha;ctx.fillStyle=ink;ctx.font='500 '+size+'px monospace';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(s,x,y);ctx.globalAlpha=1;}
function dot(x,y,r,alpha=1){ctx.globalAlpha=alpha;ctx.fillStyle=ink;ctx.beginPath();ctx.arc(x,y,r,0,tau);ctx.fill();ctx.globalAlpha=1;}
function wire(x,y,u,v,alpha=.63){let n=Math.max(1,Math.ceil(Math.hypot(u-x,v-y)/8));const c=Math.abs(u-x)>Math.abs(v-y)*2?'—':Math.abs(v-y)>Math.abs(u-x)*2?'|':(u-x)*(v-y)>0?'\\':'/';for(let i=0;i<=n;i++)txt(x+(u-x)*i/n,y+(v-y)*i/n,c,13,alpha);}
function frame(sec){
 if(!ctx||!w||!h)return;ctx.setTransform(ratio,0,0,ratio,0,0);ctx.clearRect(0,0,w,h);
 ctx.save();ctx.translate(w/2,h/2);const narrow=w<600;let s=narrow&&idx===0?Math.min(w/560,h/600):narrow&&idx===1?Math.min(w/520,h/620):narrow?Math.min(w/560,h/600):Math.min(w/1000,h/490);ctx.scale(s,s);
 if(idx===0){
  let progress=ease((sec-1.8)/3.2),N=354+Math.round(254*progress);
  for(let group=0;group<2;group++){
   let total=N+(group&&progress>=.999?1:0),cx=narrow?-92:group?250:-250,cy=narrow?(group?145:-125):-18,R=narrow?112:163;
   for(let j=0;j<total;j++){let a=j*Math.PI*(3-Math.sqrt(5)),r=R*Math.sqrt((j+.5)/total),a2=.7+.3*Math.sin(j*.12);dot(cx+Math.cos(a)*r,cy+Math.sin(a)*r,(narrow?1.65:2.3)+(narrow?1:1.5)*a2,.82);}
   if(group&&total===609){let j=608,a=j*Math.PI*(3-Math.sqrt(5)),r=R*Math.sqrt((j+.5)/total),x=cx+Math.cos(a)*r,y=cy+Math.sin(a)*r;ctx.strokeStyle=ink;ctx.lineWidth=2;ctx.beginPath();ctx.arc(x,y,10+2*Math.sin(sec*2),0,tau);ctx.stroke();}
   txt(narrow?128:cx,narrow?cy-10:185,progress>0&&progress<.999?'…':String(total),42);txt(narrow?128:cx,narrow?cy+22:220,group?'WORD PAIR B':'WORD PAIR A',16,.7);
  }
  txt(0,narrow?-279:-222,progress>=.999?'LENGTH 11':'LENGTH 10 → 11',20,.85);
  txt(narrow?128:0,narrow?10:-18,progress>=.999?'Δ 1':progress>0?'→':'Δ 0',24,.85);
 }else if(idx===1){
  const pairs=[[1],[1],[2,3],[2,3],[4,5],[4,5],[6,7],[6,7]];
  txt(0,narrow?-290:-218,narrow?'8 IDENTICAL REQUESTS':'RECOVERY SETS FOR EIGHT IDENTICAL REQUESTS',narrow?21:22,.9);
  pairs.forEach((r,i)=>{let x=narrow?(i%2-.5)*235:(i%4-1.5)*225,y=narrow?(Math.floor(i/2)-1.5)*135:i<4?-104:104,a=ease((sec-i*.46)/1.1);if(r.length>1)wire(x-45,y,x+45,y,.3+.65*a);r.forEach((v,j)=>{let X=x+(r.length===2?(j?45:-45):0);ctx.strokeStyle=ink;ctx.globalAlpha=.25+.75*a;ctx.lineWidth=2;ctx.beginPath();ctx.arc(X,y,30,0,tau);ctx.stroke();ctx.globalAlpha=1;txt(X,y,v.toString(2).padStart(3,'0'),19,.35+.65*a);});txt(x,y+55,'001',18,.3+.7*a);});
  txt(0,narrow?282:218,narrow?'2 SINGLES + 6 PAIRS = 14 COLUMNS':'2 SINGLES + 6 DISJOINT PAIRS = 14 COLUMNS',narrow?20:22,.92);
 }else if(idx===2){
  const a=pairCounts(deletionSet),b=pairCounts(deletionSet.slice(1)),p=ease((sec-2)/2.4);
  if(narrow){
   txt(0,-277,'PAIR SUMS MOD 9',25);
   txt(0,-236,p>.5?'1 · 3 · 4 · 7':'0 · 1 · 3 · 4 · 7',22,.9);
   txt(-215,-195,'SUM',17,.7);txt(-78,-195,'BEFORE',17,.7);txt(110,-195,'AFTER',17,.7);
   for(let i=0;i<9;i++){let y=-152+i*44;txt(-215,y,String(i),22);for(let j=0;j<a[i];j++)txt(-112+j*34,y,'■',26,.52);for(let j=0;j<a[i];j++)txt(76+j*34,y,'■',26,j<b[i]?1:1-p);if(i===3&&p>.9)txt(160,y,'×',25,1);}
   txt(0,267,p>.92?'SUM 3 VANISHES':'REMOVING RESIDUE 0',21); 
  }else{
  txt(0,-218,'RESIDUES MODULO NINE · DELETE 0',22);
  for(let i=0;i<9;i++){let x=-392+i*98;txt(x,-145,i===0&&p>.5?'×':deletionSet.includes(i)?'●':'○',34,i===0?1:.8);txt(x,-105,String(i),17,.75);}
  for(let i=0;i<9;i++){let x=-392+i*98;for(let j=0;j<a[i];j++)txt(x-13,68-j*38,'■',30,.38);for(let j=0;j<a[i];j++)txt(x+13,68-j*38,'■',30,j<b[i]?1:1-p);txt(x,113,String(i),20);if(i===3&&p>.9)txt(x,148,'×',27,.95);}
  wire(-450,91,450,91,.45);txt(0,190,'BEFORE (DIM)    AFTER (BRIGHT)',18,.75);txt(0,222,p>.92?'SUM 3 VANISHES':'PAIR-SUM MULTIPLICITIES',21,1);
  }
 }else{
  txt(0,narrow?-272:-218,narrow?'8 MINIMAL PRIME FILTERS':'8 MINIMAL PRIME-DIVISOR FILTERS',narrow?23:22);const step=sec>6?8:Math.max(1,Math.floor(sec/.73)+1);
  filterPrimes.forEach((p,j)=>txt(narrow?-199+j*49:-345+j*77,narrow?-206:-149,String(p),narrow?17:21,.82));
  filters.forEach((row,i)=>{let y=narrow?-154+i*52:-110+i*40,active=i<step;txt(narrow?-257:-450,y,String(i+1).padStart(2,'0'),narrow?16:18,.8);filterPrimes.forEach((p,j)=>txt(narrow?-199+j*49:-345+j*77,y,row.includes(p)?'■':'·',narrow?25:28,row.includes(p)?active?1:.14:.22));});
  txt(0,narrow?266:225,narrow?'16 → 660 · LEAST MODULUS':'LEAST MODULUS 16 → 660',narrow?23:26,.92);
 }
 ctx.restore();
}
function resize(){const b=canvas.getBoundingClientRect();w=b.width;h=b.height;ratio=Math.min(devicePixelRatio||1,2);canvas.width=Math.round(w*ratio);canvas.height=Math.round(h*ratio);frame(reduced.matches?9:elapsed);}
function setStory(i){idx=i;elapsed=0;const item=deck[i];fig.dataset.motionId=item.id;section.querySelector('.motion-index').textContent=String(i+1).padStart(2,'0')+' / '+String(deck.length).padStart(2,'0');fig.querySelector('.motion-status').textContent=item.status;fig.querySelector('.motion-title').textContent=item.title;fig.querySelector('.motion-description').textContent=item.description;fig.querySelector('.motion-paper').href='paper-'+item.id+'.html';fig.querySelector('.motion-proof').href='paper-'+item.id+'.html#proof';canvas.setAttribute('aria-label',item.alt);frame(reduced.matches?9:0);}
const held=()=>fig.contains(document.activeElement)||matchMedia('(hover:hover) and (pointer:fine)').matches&&fig.querySelector('.motion-links:hover');
function canPlay(){return visible&&!document.hidden&&!reduced.matches&&!document.documentElement.hasAttribute('data-research-scrolling')&&!document.querySelector('#find-papers[open]')}
function wake(){if(!raf&&canPlay())raf=requestAnimationFrame(tick)}
function tick(now){raf=0;if(!canPlay()){last=0;return;}if(!last)last=now;let dt=Math.min(.2,(now-last)/1000);if(now-last>=60){last=now;if(!changing&&!held())elapsed+=dt;frame(elapsed);if(elapsed>=14&&!changing&&!held()){changing=true;fig.classList.add('motion-changing');swapTimer=setTimeout(()=>{if(canPlay()&&!held())setStory((idx+1)%deck.length);else elapsed=13.3;fig.classList.remove('motion-changing');changing=false;swapTimer=0;wake();},550);}}wake();}
new IntersectionObserver(entries=>{visible=entries.some(e=>e.isIntersecting);if(!visible){last=0;cancelAnimationFrame(raf);raf=0;}wake();},{threshold:.25}).observe(section);
new ResizeObserver(resize).observe(canvas);
new MutationObserver(()=>{ink=getInk();frame(reduced.matches?9:elapsed)}).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
reduced.addEventListener('change',()=>{if(reduced.matches){clearTimeout(swapTimer);changing=false;fig.classList.remove('motion-changing');frame(9)}else wake()});

// Reserve the tallest caption at the current mobile width, so rotation
// cannot push the third screen down or pull the artwork upward.
function reserveCopy(){
 if(!matchMedia('(max-width:48rem) and (pointer:coarse)').matches){section.style.removeProperty('--motion-copy-min');return;}
 const live=fig.querySelector('.motion-copy'),width=live.getBoundingClientRect().width;if(!width)return;
 const box=live.cloneNode(true);box.setAttribute('aria-hidden','true');box.inert=true;
 Object.assign(box.style,{position:'absolute',visibility:'hidden',pointerEvents:'none',width:width+'px',minHeight:'0',height:'auto',gridTemplateRows:'auto auto'});
 section.append(box);let max=0;
 for(const item of deck){box.querySelector('.motion-status').textContent=item.status;box.querySelector('.motion-title').textContent=item.title;box.querySelector('.motion-description').textContent=item.description;max=Math.max(max,box.getBoundingClientRect().height);}
 box.remove();section.style.setProperty('--motion-copy-min',Math.ceil(max)+'px');
}
let reserveTimer,lastWidth=innerWidth;window.addEventListener('resize',()=>{if(innerWidth===lastWidth && document.documentElement.style.getPropertyValue('--research-mobile-height'))return;lastWidth=innerWidth;clearTimeout(reserveTimer);reserveTimer=setTimeout(reserveCopy,80)},{passive:true});
document.fonts.ready.then(reserveCopy);
document.addEventListener('visibilitychange',()=>{last=0;wake()});document.addEventListener('research-search',wake);document.addEventListener('research-scroll-state',()=>{last=0;wake()});setStory(0);resize();wake();
}
