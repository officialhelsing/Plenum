// Each drawing depicts a specific published claim or an explicitly labelled
// explanatory schematic. All marks and labels are rendered in monospace.
export const ids = [
'boolean-complexity-rigidity-iii','two-readers-on-short-paths','halfway-conjecture','reciprocal-branching','flat-bias-conjecture','branching-programs-for-large-circuit-size','common-miss-conjecture','finite-determination','two-forbidden-words','sparse-audit-disproof','hitting-progressions','pointwise-quadratic-recovery','sparse-audit-conjecture','three-color-one-defect-repair','projective-simplex','five-point-deletion-counts','minimal-prime-filters','exact-upper-band','residue-classes','pentagon-gluings','mersenne-moduli','mersenne-expansions','largest-shifted-cofactors','least-moduli','a-billion-tokens-later','root-orbit-precision','prime-shifted-cofactors'];
export const pigments=Object.fromEntries(ids.map(id=>[id,'ice']));
export const filterPrimes=[3,5,11,13,31,47,67,107,151,293];
export const filters=[[3,11,13],[3,13,47],[11,13,31,293],[13,31,47,293],[3,5,11,47,107,151],[3,11,47,67,107,151],[5,11,31,47,107,151,293],[11,31,47,67,107,151,293]];
export const deletionSet=[0,1,3,4,7], progressionSet=[0,2,5,7,10];
export function pairCounts(set,mod=9){let result=Array(mod).fill(0);for(let a=0;a<set.length;a++)for(let b=a+1;b<set.length;b++)result[(set[a]+set[b])%mod]++;return result;}
export function engrave(ctx,id,colors,t=0) {
 id=({samples:'boolean-complexity-rigidity-iii',branches:'branching-programs-for-large-circuit-size',cube:'flat-bias-conjecture'})[id]||id;
 if(!ids.includes(id))throw Error('Unknown paper diagram: '+id);
 const ink=colors.ink,muted=colors.muted,phase=(Math.floor(t/1.7)%4),tau=2*Math.PI;
 ctx.save();ctx.textAlign='center';ctx.textBaseline='middle';ctx.lineWidth=1;
 const txt=(x,y,s,size=10,alpha=1)=>{ctx.globalAlpha=alpha;ctx.fillStyle=ink;ctx.font='600 '+size+'px monospace';ctx.fillText(String(s),x,y);ctx.globalAlpha=1};
 // Sweep light across existing glyphs without translating or scaling any diagram.
 const glyph=(x,y,s='·',size=11,a=.7)=>{const light=.66+.34*(.5+.5*Math.cos(x*.028+y*.018-t*2.6));txt(x,y,s,size,a*light)};
 const line=(x,y,u,v,a=.65,ch=null)=>{const n=Math.max(1,Math.ceil(Math.hypot(u-x,v-y)/6)),c=ch||(Math.abs(u-x)>Math.abs(v-y)*2?'—':Math.abs(v-y)>Math.abs(u-x)*2?'|':(u-x)*(v-y)>0?'\\':'/');for(let i=0;i<=n;i++)glyph(x+(u-x)*i/n,y+(v-y)*i/n,c,8,a)};
 const box=(x,y,w,h,a=.52)=>{line(x,y,x+w,y,a);line(x+w,y,x+w,y+h,a);line(x+w,y+h,x,y+h,a);line(x,y+h,x,y,a)};
 const arrow=(x,y,u,v,a=.7)=>{line(x,y,u,v,a);glyph(u,v,Math.abs(u-x)>Math.abs(v-y)?'›':'↓',13,a)};
 const head=(s)=>txt(0,-80,s,11,.85);
 const foot=(s)=>txt(0,80,s,10,.85);
 const dots=(x,y,count,dx=8,ch='•',a=.95)=>{for(let k=0;k<count;k++)glyph(x+k*dx,y,ch,10,a)};
 const row=(a,y,x=-125,dx=20,size=10)=>a.forEach((s,i)=>txt(x+i*dx,y,s,size));
 const scaleBar=(x,y,n,max,w=180)=>{for(let i=0;i<Math.round(n/max*w/5);i++)glyph(x+i*5,y,'#',8,i<2+phase?.95:.8)};
 const graph=(nodes,edges)=>{edges.forEach(([a,b])=>line(...nodes[a],...nodes[b],.46));nodes.forEach(([x,y],i)=>glyph(x,y,i===phase%nodes.length?'●':'○',14,1))};
 switch(id){
 case 'boolean-complexity-rigidity-iii':
  head('RECOVERING SHORT DESCRIPTIONS');
  for(let i=0;i<9;i++){let y=-48+i*12;txt(-132,y,i.toString(2).padStart(4,'0'),9,.75);line(-105,y,-55,y,.55);txt(-42,y,i%3===0?'?':(i*i+i+1)%2,10);}
  box(-18,-58,72,116,.65);txt(18,-22,'SHORT',11);txt(18,-5,'SEED',13);txt(18,18,'PROGRAM',10);arrow(58,0,96,0);txt(123,-10,'f(x)',14);txt(123,12,'bits',10);foot('noisy samples → hidden polynomial · schematic');break;
 case 'two-readers-on-short-paths':
  head('TWO READERS · ONE RECORD');for(let i=0;i<11;i++)glyph(-140+i*28,0,'○',13);
  for(let i=0;i<10;i++)line(-134+i*28,0,-118+i*28,0,.65);
  for(const y of [-41,41]){for(let i=0;i<5;i++){let x=-112+i*56+(y===41?28:0);glyph(x,y,'▣',13);line(x,y,x,0,.53);}}
  txt(-128,-60,'reader A',10);txt(128,61,'reader B',10);foot('constant vs logarithmic memory · schematic');break;
 case 'halfway-conjecture':
  head('PRESCRIBE K/2 VALUES');for(let i=0;i<16;i++){const x=-135+i*18;glyph(x,-32,i<8?'■':'□',14,i<8?.95:.55);txt(x,-12,i+1,8,.7);}
  line(-143,10,143,10,.35);line(0,10,0,45,.9);txt(-72,33,'fixed',12);txt(72,33,'free',12);
  txt(0,58,'predictor accuracy ≈ 1/2 ?',12);foot('open conjecture · schematic');break;
 case 'reciprocal-branching':{
  head('ONE FIXED TEST PER PATH');const ns=[[0,-54],[-74,-20],[74,-20],[-112,16],[-38,16],[38,16],[112,16],[-133,49],[-91,49],[-59,49],[-17,49],[17,49],[59,49],[91,49],[133,49]];
  for(let i=1;i<ns.length;i++)line(...ns[(i-1)>>1],...ns[i],.58);
  ns.forEach(([x,y],i)=>glyph(x,y,i===0?'T':i<7?'○':'·',i===0?14:11,1));
  txt(-104,-43,'test T',10);txt(98,-43,'test T',10);foot('rooted tree · weighted rows · schematic');break;}
 case 'flat-bias-conjecture':{
  head('A 3/4 FLAT · F₂³');const n=[[ -95,-31],[-45,-31],[-95,19],[-45,19],[25,-12],[75,-12],[25,38],[75,38]];
  const a=[1,1,1,0,1,0,0,0];
  for(let j=0;j<8;j++)for(let d of [1,2,4])if(!(j&d))line(...n[j],...n[j|d],.4);
  box(-108,-44,76,76,.8);n.forEach(([x,y],i)=>{glyph(x,y,a[i]?'●':'○',16);txt(x,y+16,i.toString(2).padStart(3,'0'),8,.7)});
  txt(112,-20,'3 / 4',18);txt(112,3,'same',10);foot('example: every nonzero shift changes ≥ 4 of 8');break;}
 case 'branching-programs-for-large-circuit-size':{
  head('BOUNDED-READ BRANCHING PROGRAM');let levels=[1,2,4,3,2,1],ns=levels.map((n,j)=>Array.from({length:n},(_,i)=>[-126+j*50,(i-(n-1)/2)*35]));
  for(let j=0;j<ns.length-1;j++)ns[j].forEach((a,i)=>ns[j+1].forEach((b,k)=>{if((i+k)%2===0||k===0)line(...a,...b,.35)}));
  ns.forEach((level,j)=>level.forEach(([x,y],i)=>glyph(x,y,i===0?'●':'○',13)));
  row(['x₁','x₂','x₃','x₂','x₄','ACCEPT'],61,-126,50,9);foot('query graph · one accepting path · schematic');break;}
 case 'common-miss-conjecture':
  head('ONE HIDDEN POLYNOMIAL · MANY READERS');box(-150,-43,82,86);txt(-109,-14,'f(x)',16);txt(-109,14,'hidden',11);
  for(let j=0;j<4;j++){let y=-51+j*34;arrow(-66,0,-30,y,.47);box(-29,y-11,86,22,.45);txt(14,y,'reader '+(j+1),10);arrow(58,y,105,y,.6);glyph(123,y,'×',18,.95);}
  foot('all permitted pairs fail? · OPEN');break;
 case 'finite-determination':
  head('MATCH THROUGH 4m − 5');for(let j=0;j<2;j++){let y=-31+j*52;for(let i=0;i<9;i++)glyph(-136+i*28,y,'═',12,.75);line(88,y,110,y,.7);glyph(124,y,j?'●':'○',16);}
  line(105,-56,105,54,.55);txt(36,-55,'same counts',10);txt(122,49,'Δ=1',13);foot('at most two sequences; next counts differ by one');break;
 case 'two-forbidden-words':{
  head('THE ELEVENTH LETTER');for(let j=0;j<2;j++){let cx=j?76:-76,N=608+j;for(let i=0;i<N;i++){let a=i*Math.PI*(3-Math.sqrt(5)),r=43*Math.sqrt((i+.5)/N);glyph(cx+Math.cos(a)*r, -5+Math.sin(a)*r, i===608?'●':'·',6,i===608?1:.8);}txt(cx,53,N,18);}
  txt(0,-59,'354 each at length 10',10);foot('length 11: difference = 1');break;}
 case 'sparse-audit-disproof':{
  head('REVERSIBLE EDIT · Q² BITS');for(let i=0;i<8;i++)for(let j=0;j<8;j++){let x=-133+i*13,y=-48+j*13;glyph(x,y,i===3?'●':(i+j)%2?'1':'0',9,i===3?1:.5);}
  arrow(-22,0,37,0);for(let i=0;i<8;i++)for(let j=0;j<8;j++)glyph(49+i*13,-48+j*13,i===3?'○':(i+j)%2?'1':'0',9,i===3?1:.5);
  txt(0,64,'≤ Q changes',11);foot('Q^(1+o(1)) entropy · counterexample schematic');break;}
 case 'hitting-progressions':{
  head('PERIOD 13 · FIVE MARKS');const set=new Set(progressionSet);for(let i=0;i<13;i++){let x=-138+i*23;glyph(x,-8,set.has(i)?'■':'□',16,set.has(i)?1:.55);txt(x,12,i,9);}
  for(let i of [0,6,12]){let x=-138+i*23;line(x,-20,x,-40,.65);}line(-138,-40,138,-40,.55);txt(0,-53,'0, 6, 12',11);
  line(-138,30,-92,30,.7);txt(-115,44,'0,1,2',9);txt(55,44,'step 1 or 6',11);foot('5 / 13 · exact periodic minimizer');break;}
 case 'pointwise-quadratic-recovery':
  head('GF(32) · 1,024 SEEDS');for(let i=0;i<32;i++){let x=-143+(i%16)*12,y=-53+Math.floor(i/16)*16;glyph(x,y,'▪',9,i===phase*8?1:.6);}
  arrow(-85,-16,-85,15);box(-142,16,116,39,.65);txt(-84,29,'degree 2',12);txt(-84,44,'pointwise',10);box(26,16,116,39,.65);txt(84,29,'degree 3',12);txt(84,44,'uniform',10);
  txt(90,-39,'10,240',17);txt(90,-19,'coordinate cases',9);foot('finite certificate vs one universal formula');break;
 case 'sparse-audit-conjecture':
  head('THE ORIGINAL ENTROPY CONJECTURE');for(let i=0;i<10;i++)for(let j=0;j<7;j++)glyph(-140+i*12,-43+j*13,(i+j)%3?'0':'1',10,j===2?1:.45);
  arrow(-16,0,26,0);txt(91,-23,'Q^(1+δ)',16);txt(91,0,'entropy?',12);line(34,18,148,18,.6);txt(91,41,'DISPROVED',12);foot('original claim; see the counterexample');break;
 case 'three-color-one-defect-repair':{
  head('ONE BROKEN BOND · WANG TILES');const marks=['A','B','C'];for(let r=0;r<3;r++)for(let c=0;c<4;c++){let x=-91+c*47,y=-50+r*38;box(x,y,43,34,.45);txt(x+21,y+7,marks[(r+c+(r===1&&c===1?1:0))%3],8);txt(x+7,y+17,marks[(r+c+1)%3],8);txt(x+35,y+17,marks[(r+c+2)%3],8);txt(x+21,y+27,marks[(r+c+1)%3],8);}
  glyph(-23,-14,'×',17);txt(112,-16,'1',18);txt(112,3,'defect',10);foot('one tile changes per move · schematic');break;}
 case 'projective-simplex':{
  head('EIGHT REQUESTS · FOURTEEN COLUMNS');const req=[[1],[1],[2,3],[2,3],[4,5],[4,5],[6,7],[6,7]];req.forEach((r,i)=>{let x=(i%4-1.5)*76,y=i<4?-31:34;r.forEach((v,j)=>{let X=x+(r.length>1?(j?16:-16):0);glyph(X,y,'◯',21,.85);txt(X,y,v.toString(2).padStart(3,'0'),8);});if(r.length===2)line(x-6,y,x+6,y,.95);txt(x,y+21,'001',9,.8);});foot('2 singles + 6 disjoint pairs · binary simplex');break;}
 case 'five-point-deletion-counts':{
  head('DELETE 0 · PAIR SUMS MOD 9');const set=new Set(deletionSet);for(let i=0;i<9;i++){let x=-128+i*32;glyph(x,-52,i===0?'×':set.has(i)?'●':'○',15);txt(x,-37,i,9);}
  let a=pairCounts(deletionSet),b=pairCounts(deletionSet.slice(1));
  for(let i=0;i<9;i++){let x=-128+i*32;for(let j=0;j<a[i];j++)glyph(x-6,8-j*12,'■',12,.65);for(let j=0;j<b[i];j++)glyph(x+6,8-j*12,'■',12,1);if(a[i]>0&&b[i]===0)glyph(x,27,'×',13);txt(x,44,i,10);}
  txt(0,62,'before (dim) / after (bright)',9);foot('worked example: sum 3 vanishes');break;}
 case 'minimal-prime-filters':{
  head('EIGHT INCLUSION-MINIMAL SIEVES');filterPrimes.forEach((p,j)=>txt(-109+j*24,-52,p,9));
  filters.forEach((r,i)=>{const y=-37+i*12;txt(-143,y,i+1,9);filterPrimes.forEach((p,j)=>glyph(-109+j*24,y,r.includes(p)?'■':'·',11,r.includes(p)?1:.35));});
  foot('prime-divisor tests · least modulus 16 → 660');break;}
 case 'exact-upper-band':
  head('n = 73 · EXACT UPPER BAND');txt(-113,-33,'i = 7',11);scaleBar(-70,-33,239,239,184);txt(132,-33,239,11);txt(-113,9,'i = 11',11);scaleBar(-70,9,167,239,184);txt(76,9,167,11);line(-76,34,149,34,.42);txt(37,53,'only indices 7 and 11',11);foot('two largest shifted cofactors');break;
 case 'residue-classes':{
  head('COFACTOR 107 · SHARP CUTOFFS');[4,12,36,108].forEach((m,i)=>{let y=-48+i*32;txt(-121,y,m,12);for(let j=0;j<7;j++)glyph(-66+j*28,y,j<1+2*i?'■':'·',14,j<1+2*i?1:.22);txt(136,y,1+2*i,11);});
  foot('1, 3, 5, 7 classes · prime 401 needs 108');break;}
 case 'pentagon-gluings':{
  head('PARITY OF GLUED PENTAGONS');for(let k=0;k<4;k++){let cx=-114+k*76;let p=Array.from({length:5},(_,i)=>[cx+Math.cos(-Math.PI/2+tau*i/5)*25,Math.sin(-Math.PI/2+tau*i/5)*33-8]);for(let j=0;j<5;j++)line(...p[j],...p[(j+1)%5],.85);p.forEach(([x,y])=>glyph(x,y,'○',10));if(k<3)line(cx+26,-8,cx+50,-8,.7);txt(cx,41,k===phase?'−':'+',14);}
  foot('cyclic-order parity determines 2 or 0 mod 3');break;}
 case 'mersenne-moduli':
  head('k = 2^m − 1 · ODD m');for(let j=0;j<5;j++){let x=-124+j*62;glyph(x,-20,'○',18);txt(x,3,j<3?'class':'−'+(5-j),11);glyph(x,32,j<3?'·':'▲',16,j<3?.4:1);}
  txt(0,-52,'m covered classes · (m−1)/2 witnesses each',9);foot('−1 and −2 attain the largest minimum · schematic');break;
 case 'mersenne-expansions':
  head('WITNESSES → EXPANSIONS');for(let j=0;j<5;j++){let y=-49+j*24;txt(-120,y,'class '+(j+1),10);line(-85,y,-43,y,.55);glyph(-33,y-5,'•',10);glyph(-33,y+5,'•',10);if(j<3){line(-29,y-5,40,y,.6);line(-29,y+5,40,y,.6);glyph(46,y,'●',14);}else{line(-29,y-5,40,y-5,.6);line(-29,y+5,40,y+5,.6);glyph(46,y-5,'●',10);glyph(46,y+5,'●',10);}txt(107,y,j<3?'1 expansion':'2 expansions',10);}
  foot('three exceptional classes · h = 5 example of counts');break;
 case 'largest-shifted-cofactors':{
  head('TOP FIFTH OF MAXIMUM EXCESS');let x=-124;line(x,50,139,50,.6);line(x,-56,x,50,.6);let y=29;line(x,y,139,y,.9);txt(104,y-11,'1/5 MAX',10);for(let i=0;i<5;i++){let xx=-80+i*48;for(let j=0;j<Math.max(1,15-i*3);j++)glyph(xx,44-j*6,'#',9,.75);if(i<4)glyph(xx,-51+i*18,'▲',11,1);}foot('1–5 ranked cofactors · threshold schematic');break;}
 case 'least-moduli':
  head('q = 127 · LEAST SEARCH MODULUS');[4,8,16,32].forEach((v,i)=>{const y=47-i*29;line(-115,y,100,y,.35);txt(-137,y,v,11);});line(112,47,112,-40,.85);glyph(112,-40,'▲',13);txt(16,-52,'7 admissible classes',11);txt(18,-22,'379 needs 32',16);foot('first qualifying exponent determines minimum');break;
 case 'a-billion-tokens-later':
  head('1.313 BILLION TOKENS · 3H 46M');const labs=[['COFACTOR','76,441'],['TREE','≤16 vertices'],['FIVE PORTS','37 queries']];
  labs.forEach(([a,b],i)=>{let x=-105+i*105;box(x-45,-32,90,65,.62);txt(x,-13,a,10);txt(x,11,b,10);});for(let i=0;i<2;i++)arrow(-58+i*105,0,-48+i*105,0,.55);foot('98.71% cached input · three checkable investigations');break;
 case 'root-orbit-precision':{
  head('ROOT ORBITS · TREE RECONSTRUCTION');const n=[[-100,12],[-49,12],[0,12],[49,12],[100,12],[-49,-37],[-49,49],[49,-37],[49,49]];
  graph(n,[[0,1],[1,2],[2,3],[3,4],[1,5],[1,6],[3,7],[3,8]]);box(-64,-52,30,114,.42);box(34,-52,30,114,.42);txt(-49,-66,'orbit A',10);txt(49,-66,'orbit A',10);foot('symmetric attachment points · schematic');break;}
 case 'prime-shifted-cofactors':
  head('p = 76,441 · UNIQUE PRIME COFACTOR');for(let i=0;i<9;i++)glyph(-128+i*32,-34,i===8?'●':'×',15,i===8?1:.45);txt(0,-13,'9 unordered candidate rows',11);arrow(0,0,0,21);txt(0,37,'(3, 55, 659)',20);foot('only prime shifted cofactor · modulus 660');break;
 }
 ctx.restore();
}
