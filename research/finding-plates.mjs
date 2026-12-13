// Research plates are generated from the examples in findings.json. Keep all
// coordinates in a common viewBox so text and strokes scale together.
const W = 520, H = 308;
const ice = 'var(--ice)', gold = 'var(--gold)', iris = 'var(--iris)';
const ink = 'var(--ink)', muted = 'var(--muted)', rule = 'var(--rule)', paper = 'var(--paper)';
const n = x => +x.toFixed(2);
const seq = (length, f) => Array.from({length}, (_, i) => f(i)).join('');
const point = (x,y,r,i,d) => [n(x+r*Math.sin(i*2*Math.PI/d)),n(y-r*Math.cos(i*2*Math.PI/d))];
const line = ([x,y],[a,b],color=rule,width=1,opts='') =>
  `<path d="M${x} ${y}L${a} ${b}" stroke="${color}" stroke-width="${width}" ${opts}/>`;
const disk = (x,y,r,fill,stroke='none',sw=1) =>
  `<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}" stroke="${stroke}" stroke-width="${sw}"/>`;
const label = (x,y,s,size=18,c=ink,align='middle',face='') =>
  `<text x="${x}" y="${y}" text-anchor="${align}" font-size="${size}" fill="${c}" class="${face}">${s}</text>`;
const caps = (x,y,s,align='middle') => label(x,y,s,15,muted,align,'caps');
function pin(x,y,c,r=5) {
  return disk(x,y,r*3.6,c===gold?'url(#ochre)':'url(#frost)') + disk(x,y,r,c) + disk(x,y,r*.42,ink);
}
function dial(x,y,r,divisions) {
  return disk(x,y,r,'none',rule,.85) + seq(divisions,i => {
    const emphasis=i%5===0;
    return line(point(x,y,r+3,i,divisions),point(x,y,r+(emphasis?9:5),i,divisions),rule,emphasis?1.5:1);
  });
}
function plate(title,body) {
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}" fill="none" stroke-linecap="round">
<title>${title}</title>
<style>
:root { --paper:#090c10;--ink:#f2f4f5;--muted:#adbdcb;--rule:#343e48;--ice:#96d2ff;--gold:#ffcb83;--iris:#c7adff; }
@media (prefers-color-scheme:light), print {
  :root { --paper:#f5f7fa;--ink:#121e2c;--muted:#415568;--rule:#c7d2dc;--ice:#126796;--gold:#9b4c07;--iris:#7051a1; }
}
text{font-family:"Helvetica Neue",Arial,sans-serif;font-variant-numeric:tabular-nums}
.caps{font-family:Consolas,"Courier New",monospace;letter-spacing:1.2px}
.serif{font-family:Georgia,"Times New Roman",serif;font-style:italic}
</style>
<defs>
<radialGradient id="air" cx=".28" cy=".02" r=".98"><stop stop-color="${ice}" stop-opacity=".065"/><stop offset="1" stop-color="${ice}" stop-opacity="0"/></radialGradient>
<radialGradient id="frost"><stop stop-color="${ice}" stop-opacity=".36"/><stop offset="1" stop-color="${ice}" stop-opacity="0"/></radialGradient>
<radialGradient id="ochre"><stop stop-color="${gold}" stop-opacity=".38"/><stop offset="1" stop-color="${gold}" stop-opacity="0"/></radialGradient>
<linearGradient id="band" x2="0" y2="1"><stop stop-color="${gold}" stop-opacity=".01"/><stop offset="1" stop-color="${gold}" stop-opacity=".16"/></linearGradient>
</defs>
<rect width="520" height="308" fill="${paper}"/><rect width="520" height="308" fill="url(#air)"/>
${body}
</svg>\n`;
}

// Fix the colours incident at vertex zero to quotient by permutations.
function pentagon(cx, order) {
  const pts=Array.from({length:10},(_,i)=>point(cx,135,i<5?81:38,i%5,5));
  const edges=[[0,1],[0,4],[0,5],[1,2],[2,3],[3,4]];
  for(let i=1;i<5;i++) edges.push([i,i+5]);
  for(let i=0;i<5;i++) edges.push([order[i]+5,order[(i+1)%5]+5]);
  const used=Array(10).fill(0), colors=[], solutions=[];
  function visit(i) {
    if(i===edges.length) {solutions.push([...colors]);return;}
    const [a,b]=edges[i];
    for(const c of i<3?[i]:[0,1,2]){
      const bit=1<<c;
      if((used[a]|used[b])&bit) continue;
      used[a]|=bit;used[b]|=bit;colors.push(c);
      visit(i+1);
      colors.pop();used[a]^=bit;used[b]^=bit;
    }
  }
  visit(0);
  const count=solutions.length;
  if(count!==(order[3]===3?5:3)) throw Error('Unexpected colouring count');
  let g=dial(cx,135,104,50);
  edges.forEach(([a,b],i)=>{
    const c=[ice,iris,gold][solutions[0][i]];
    if(i===14 && count===3)g+=line(pts[a],pts[b],paper,8);
    g+=line(pts[a],pts[b],c,2.7);
  });
  pts.forEach(([x,y],i)=>{
    if(i<5) g+=disk(x,y,14,paper,rule,1.6)+label(x,y+6,i,17);
    else g+=disk(x,y,4.3,ink,paper,1.6);
  });
  return g+label(cx,286,count+' colorings',21);
}
function pentagons(){
  return pentagon(132,[0,1,2,3,4])+line([260,33],[260,273])+pentagon(388,[0,1,2,4,3]);
}
function remainders() {
  const data=[[103,0],[95,1],[71,1],[106,2],[104,2],[98,3],[80,3]];
  const x=i=>158+102*i, y=i=>77+32*i;
  let g=caps(28,38,'LIMIT','start');
  [4,12,36,108].forEach((cut,i)=>{
    g+=line([x(i),53],[x(i),283],rule,1,'stroke-dasharray="2 5"') + label(x(i),39,cut,20);
  });
  data.forEach(([r,k],i)=>{
    g+=label(80,y(i)+6,r,19,ink,'end')+line([98,y(i)],[x(k),y(i)],rule,1);
    if(k<3)g+=line([x(k),y(i)],[x(3),y(i)],ice,1.7,'opacity=".68"');
    g+=pin(x(k),y(i),gold,6);
    for(let j=k+1;j<=3;j++)g+=disk(x(j),y(i),4,ice);
  });
  return g;
}
function sums(cx,set){
  function support(a) {
    const result=new Set();
    for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)result.add((a[i]+a[j])%9);
    return result;
  }
  const without=support(set.slice(1));
  const lost=[...support(set)].filter(s=>!without.has(s)).sort();
  const q=i=>point(cx,135,81,i,9);
  let g=dial(cx,135,81,45);
  for(const a of set) for(const b of set) if(a<b && (a!==0 || !lost.includes(b)))g+=line(q(a),q(b),ice,1.25,'opacity=".42"');
  for(const a of lost)g+=line(q(0),q(a),gold,2.6);
  for(let i=0;i<9;i++){
    const [x,y]=q(i),[tx,ty]=point(cx,135,108,i,9);
    g+=label(tx,ty+6,i,18,!i||lost.includes(i)?gold:set.includes(i)?ink:muted);
    if(!i)g+=disk(x,y,9,paper,gold,2)+line([x-3.5,y-3.5],[x+3.5,y+3.5],gold,1.6)+line([x-3.5,y+3.5],[x+3.5,y-3.5],gold,1.6);
    else if(set.includes(i))g+=pin(x,y,lost.includes(i)?gold:ice,5.2);
    else g+=disk(x,y,3.7,rule);
  }
  return g+label(cx,286,'Lost '+lost.join(', '),21);
}
function upperBand(){
  const values=[7,11,15,39,167,239];
  const y=v=>n(248-v*.79);
  const cut=y(167);
  let g=`<rect x="28" y="16" width="464" height="${cut-16}" fill="url(#band)"/>`;
  g+=line([28,cut],[492,cut],gold,1,'stroke-dasharray="5 6" opacity=".65"');
  g+=label(43,cut-17,'Upper band',20,gold,'start');
  g+=line([28,248],[492,248])+label(260,287,'Cofactors for n = 73',19,muted);
  values.forEach((value,i)=>{
    const x=62+79*i,c=value>=167?gold:ice;
    g+=line([x,248],[x,y(value)],c,2.6)+pin(x,y(value),c,5.6)+label(x,y(value)-16,value,21,c);
  });
  return g;
}
function routes(y,den,pairs,meet){
  const shift=meet?0:22;
  let g=label(47,y-9,4,24,ink,'middle','serif')+line([26,y],[68,y],ink,1.5)+label(47,y+26,den,24,ink,'middle','serif');
  for(let i=0;i<2;i++){
    const d=i?1:-1,c=i?gold:ice;
    const a=y+32*d,b=y+shift*d;
    const path=`M91 ${y} C154 ${y} 173 ${a} 225 ${a} S323 ${b} 376 ${b}`;
    g+=`<path d="${path}" stroke="${c}" stroke-width="8" opacity=".08"/><path d="${path}" stroke="${c}" stroke-width="2.6"/>`;
    g+=pin(225,a,c)+label(225,a+(i?25:-13),pairs[i],18,c);
    if(!meet)g+=disk(376,b,6,paper,c,2.4);
  }
  if(meet)g+=disk(376,y,6,paper,ink,2.4);
  return g+disk(91,y,6,paper,ink,2.4)+label(447,y+7,meet?'1 triple':'2 triples',20);
}
function indices(){
  const x=m=>55+(m-1)*15,y=i=>67+(i-1)*42;
  let g=label(28,36,'i',22,muted,'middle','serif')+label(260,282,'Index i  ·  Input m',18,muted);
  for(const m of [1,5,10,15,20,25,30]){
    g+=label(x(m),36,m,18,m===30?gold:ink)+line([x(m),48],[x(m),251],rule,.9);
  }
  g+=`<rect x="481" y="49" width="18" height="204" rx="9" fill="${gold}" fill-opacity=".14" stroke="${gold}" stroke-opacity=".65"/>`;
  [1,2,3,2,5].forEach((period,j)=>{
    g+=label(28,y(j+1)+6,j+1,18);
    for(let m=1;m<=30;m++){
      const cx=x(m),cy=y(j+1);
      if(m===30)g+=pin(cx,cy,gold,5);
      else if(m%period===0)g+=disk(cx,cy,4.55,ice);
      else g+=disk(cx,cy,1.8,rule);
    }
  });
  return g;
}
const renderers={
  'pentagon-gluings':pentagons,
  'residue-classes':remainders,
  'five-point-deletion-counts':()=>sums(132,[0,1,3,5,6])+line([260,33],[260,273])+sums(388,[0,2,3,4,6]),
  'exact-upper-band':upperBand,
  'mersenne-expansions':()=>routes(80,61,['(1, 8)','(2, 2)'],true)+line([26,154],[494,154])+routes(228,89,['(1, 1)','(4, 2)'],false),
  'largest-shifted-cofactors':indices
};
export function renderFinding(paper, title) {
  const draw=renderers[paper];
  return draw ? plate(title,draw()) : null;
}
