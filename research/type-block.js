// The face lives in this file as editable character cells. Each hash is a
// full block. The light right/bottom return is traced around the resulting ink.
const letters={
 M:['##   ##','### ###','#######','## # ##','##   ##','##   ##','##   ##'],
 A:[' #### ','##  ##','##  ##','######','##  ##','##  ##','##  ##'],
 T:['######','######','  ##  ','  ##  ','  ##  ','  ##  ','  ##  '],
 H:['##  ##','##  ##','##  ##','######','##  ##','##  ##','##  ##'],
 I:['##','##','##','##','##','##','##'],
 N:['##  ##','### ##','######','## ###','##  ##','##  ##','##  ##'],
 S:[' #####','##    ','##    ',' #### ','    ##','    ##','##### '],
 C:[' #### ','##  ##','##    ','##    ','##    ','##  ##',' #### '],
 P:['##### ','##  ##','##  ##','##### ','##    ','##    ','##    '],
 V:['##  ##','##  ##','##  ##','##  ##','##  ##',' #### ','  ##  '],
};
const slim={
 A:'0e11111f111111',B:'1e11111e11111e',C:'0f10101010100f',D:'1e11111111111e',E:'1f10101e10101f',
 F:'1f10101e101010',G:'0f10101711110f',H:'1111111f111111',I:'1f04040404041f',L:'1010101010101f',
 M:'111b1515111111',N:'11191515131111',O:'0e11111111110e',P:'1e11111e101010',R:'1e11111e141211',
 S:'0f10100e01011e',T:'1f040404040404',U:'1111111111110e',V:'11111111110a04',' ':'00000000000000'
};
function rowsFor(text,small){
  const pieces=[...text].map(letter=>small?slim[letter].match(/../g).map(v=>parseInt(v,16).toString(2).padStart(5,'0').replaceAll('0',' ').replaceAll('1','#')):letters[letter]);
  return Array.from({length:7},(_,j)=>pieces.map(a=>a[j]).join(small?' ':'  '));
}
const day=()=>document.documentElement.dataset.theme==='light';
function block(host,text,small=false){
  const grid=rowsFor(text,small),cols=grid[0].length;
  const sheet=document.createElement('canvas');sheet.className='block-print';sheet.setAttribute('aria-hidden','true');
  const ctx=sheet.getContext('2d');
  const overlap=small?0:.93;
  const has=(x,y)=>grid[y]?.[x]==='#';
  host.classList.add('lettered');host.append(sheet);
  const data=grid.map((s,y)=>s.replaceAll('#','█')).join('\n');
  sheet.textContent=data;
  let size=0;
  function draw(step=-20){
    const w=sheet.clientWidth,h=sheet.clientHeight;
    if(!w||!h)return;
    const d=Math.min(3,Math.max(2,devicePixelRatio));
    if(size!==w||sheet.height!==Math.round(h*d)){
      sheet.width=Math.round(w*d);sheet.height=Math.round(h*d);size=w;
    }
    const light=day(),ink=light?'#111211':'#f5f5f0';
    ctx.setTransform(1,0,0,1,0,0);ctx.clearRect(0,0,sheet.width,sheet.height);
    const dx=sheet.width/(cols+overlap),dy=sheet.height/(7+overlap);
    const X=i=>Math.round(i*dx),Y=j=>Math.round(j*dy);
    function bar(x,y,u,v){
      ctx.fillRect(X(x),Y(y),X(x+u)-X(x),Y(y+v)-Y(y));
    }
    if(!small){
      // Double-line box drawing on the two exposed edges.
      ctx.fillStyle=light?'#4f5149':'#9a9e94';
      for(let y=0;y<7;y++)for(let x=0;x<cols;x++){
        if(!has(x,y))continue;
        for(const delta of [.39,.8]){
          if(!has(x+1,y))bar(x+1+delta,y+delta,.14,1.11);
          if(!has(x,y+1))bar(x+delta,y+1+delta,1.14,.102);
          if(!has(x+1,y)&&!has(x,y+1)){
            bar(x+1+delta,y+1+delta,.14,.105);
          }
        }
      }
    }
    for(let y=0;y<7;y++)for(let x=0;x<cols;x++){
      if(!has(x,y))continue;
      const f=step-x-y*.49;
      ctx.fillStyle=ink;
      if(small||f<0||f>11){
        bar(x,y,1,1);
      }else{
        const mask=f>2.5&&f<8.5?3:5;
        for(let j=0;j<6;j++)for(let i=0;i<4;i++){
          if((i+3*j+x+y)%6<mask)bar(x+i/4,y+j/6,.25,1/6);
        }
      }
    }
  }
  new ResizeObserver(()=>draw()).observe(host);
  new MutationObserver(()=>draw()).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});
  draw();
  return (progress)=>draw(progress*(cols+16));
}
const title=document.querySelector('#institution-title');
const strike=block(title,'MATHINSTINCT');
block(document.querySelector('#recent-title'),'SELECTED RESEARCH',true);
block(document.querySelector('#findings-title'),'FINDINGS IN BRIEF',true);
block(document.querySelector('.pnp-title'),'P VS NP',true);
const intro=document.querySelector('.company-intro');
const reduced=matchMedia('(prefers-reduced-motion: reduce)');
const captions=[
    intro.textContent,
    'How many examples does it take to suspect a law?',
    'A single counterexample can outlive a thousand confirmations.',
    'Which part of a proof was hiding in the question?',
    'Two counts agree for ten steps. What changes on the eleventh?',
    'What does a tree remember about its missing branches?',
    'One case refuses to fit. Sometimes that is the discovery.',
    'Where does a pattern end and a theorem begin?',
    'What can two readers know without sharing the whole page?',
    'A proof settles one question. Which question does it leave behind?'
  ];
const span=document.createElement('span');
span.textContent=intro.dataset.opening=captions[0];intro.replaceChildren(span);
const visible=new Set();
let wait,kind,show,finish,frame,order=[];
function sync(){
  clearInterval(wait);clearInterval(kind);clearTimeout(show);clearTimeout(finish);cancelAnimationFrame(frame);
  intro.classList.remove('changing','revealing');strike(1);
  if(reduced.matches||document.hidden||document.querySelector('dialog[open]'))return;
  if(visible.has(title)) {
    kind=setInterval(()=>{
      const start=performance.now();
      function run(now){
        const t=Math.min(1,(now-start)/1070);
        strike(t);if(t<1)frame=requestAnimationFrame(run);
      }
      frame=requestAnimationFrame(run);
    },6100);
  }
  if(visible.has(intro)){
    wait=setInterval(()=>{
      const sel=getSelection();
      if(sel&&!sel.isCollapsed&&intro.contains(sel.anchorNode))return;
      if(!order.length)order=captions.filter(s=>s!==span.textContent);
      const n=Math.floor(Math.random()*order.length);
      intro.classList.add('changing');
      show=setTimeout(()=>{span.textContent=order.splice(n,1)[0];intro.classList.add('revealing')},680);
      finish=setTimeout(()=>intro.classList.remove('changing','revealing'),1610);
    },11200);
  }
}
const exposure=new IntersectionObserver(entries=>{
  entries.forEach(e=>e.isIntersecting?visible.add(e.target):visible.delete(e.target));sync();
});
exposure.observe(title);exposure.observe(intro);
reduced.addEventListener('change',sync);
document.addEventListener('visibilitychange',sync);
document.addEventListener('research-search',sync);
