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
 // Card space opens the source; title and specialized controls keep their native actions.
 function openProblemCard(e){
  if(e.defaultPrevented||e.button!==0||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey||!(e.target instanceof Element)||e.target.closest('a,button,input,select,label')||window.getSelection()?.toString())return;
  const link=e.target.closest('li[data-agent-hash]')?.querySelector('h4 a');
  if(link)window.location.assign(link.href);
 }
 list.addEventListener('click',openProblemCard);
 match.addEventListener('click',openProblemCard);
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
   badge.addEventListener('click',()=>{match.replaceChildren(card(r,true));document.dispatchEvent(new CustomEvent('akasha:public-locate-hash',{detail:r.hash}));});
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
   const batch=queue.splice(0,100-presented.size);
   const rows=await Promise.all(batch.map(async r=>({...r,hash:Array.from(new Uint8Array(await crypto.subtle.digest('SHA-384',encoder.encode('plenum.akasha.problem-agent/1\0'+r.id))),v=>v.toString(16).padStart(2,'0')).join('')})));
   for(const r of rows){presented.set(r.hash,r);if(list.childElementCount<5)list.append(card(r));}
   status.textContent=presented.size+' problem identities indexed';
  }catch{status.textContent='Catalogue identity lookup unavailable in this browser.';}
  finally{busy=false;}
 }
 lookup.addEventListener('submit',e=>{
  e.preventDefault();const q=lookup.elements.namedItem('hash').value.trim().replace(/^#/,'').toLowerCase();
  const rows=/^[a-f0-9]{8,96}$/.test(q)?[...presented.values()].filter(r=>r.hash.startsWith(q)):[];
  match.replaceChildren();
  if(rows.length!==1){match.append(make('li',rows.length?'More than one match. Enter more of the hash.':'No previewed match. Enter at least 8 hex characters.'));return;}
  match.append(card(rows[0],true));
 });
 const results=catalogue.querySelector('#results')||catalogue;
 new MutationObserver(stage).observe(results,{childList:true,subtree:true});
 document.addEventListener('visibilitychange',stage);
 stage();
})()
;(() => {
 const section=document.getElementById('akasha-public'),catalogue=document.getElementById('card-grid'),svg=document.getElementById('public-agent-map');
 if(!section||!catalogue||!svg)return;
 const desc=section.querySelector('[data-public-map-status]'),ns='http://www.w3.org/2000/svg',enc=new TextEncoder();
 const records=new Map(),pending=new Map(),nodes=new Map();let selected='',previous='';
 const mapColor='#A8DEED';
 const mobile=matchMedia('(max-width:51rem)');
 try{previous=sessionStorage.getItem('plenum.akasha.public-selection.v1')||'';}catch{}
 const el=(tag,attrs={})=>{const n=document.createElementNS(ns,tag);for(const [k,v] of Object.entries(attrs))n.setAttribute(k,String(v));return n;};
 const points=el('g');
 const guide=el('path',{class:'public-map-guide'});
 svg.prepend(guide,points);
 function geometry(){return mobile.matches?{w:640,h:500,x:48,y:42}:{w:1120,h:400,x:150,y:46};}
 function position(hash){const g=geometry();return [g.x+(g.w-2*g.x)*parseInt(hash.slice(0,8),16)/4294967295,g.y+(g.h-2*g.y)*parseInt(hash.slice(8,16),16)/4294967295];}
 function reposition(){const g=geometry();svg.setAttribute('viewBox','0 0 '+g.w+' '+g.h);guide.setAttribute('d',Array.from({length:17},(_,i)=>'M'+(g.w*i/16)+' 0V'+g.h).join('')+Array.from({length:9},(_,i)=>'M0 '+(g.h*i/8)+'H'+g.w).join(''));for(const node of nodes.values()){const [x,y]=position(node.dataset.mapIdentity);for(const c of node.querySelectorAll('circle')){c.setAttribute('cx',x);c.setAttribute('cy',y);}const hit=node.querySelector('.public-map-hit');if(hit)hit.setAttribute('r',mobile.matches?17:12);}}
 mobile.addEventListener('change',reposition);reposition();
 function label(){
  if(selected&&records.has(selected)){
   const r=records.get(selected);desc.textContent=r.title+' · #'+r.hash+' · Public problem identity, not live compute.';
  }else desc.textContent=records.size+' public problem '+(records.size===1?'identity':'identities')+' mapped';
 }
 function focus(id,scroll=false){
  if(!records.has(id))return;
  nodes.get(selected)?.classList.remove('selected');selected=id;nodes.get(id)?.classList.add('selected');
  try{sessionStorage.setItem('plenum.akasha.public-selection.v1',id);}catch{}
  label();if(scroll){desc.focus({preventScroll:true});desc.scrollIntoView({block:'nearest'});}
 }
 async function see(id,title){
  if(records.has(id))return;
  if(pending.has(id))return pending.get(id);
  const task=(async()=>{
  try{
   const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-384',enc.encode('plenum.akasha.problem-agent/1\0'+id))),v=>v.toString(16).padStart(2,'0')).join('');
   const color=mapColor;
   const [x,y]=position(hash);
   const n=el('a',{href:'#public-map-status',class:'public-map-node','aria-label':title+' public problem identity','data-map-identity':hash,'data-problem-color':color});
   const tooltip=el('title');tooltip.textContent=title+' · #'+hash;
   n.append(tooltip,el('circle',{cx:x,cy:y,r:mobile.matches?17:12,class:'public-map-hit'}),el('circle',{cx:x,cy:y,r:4,class:'public-map-point',fill:color}));
   n.addEventListener('click',e=>{e.preventDefault();focus(id,true);});points.append(n);records.set(id,{hash,title,color});nodes.set(id,n);
   if(previous===id&&!selected)focus(id);else label();
  }finally{pending.delete(id);}
  })();pending.set(id,task);return task;
 }
 function data(card){
  const id=card.querySelector('[data-problem]')?.dataset.problem;
  if(!id||!/^[A-Za-z0-9_.-]{1,500}$/.test(id)||card.hidden)return null;
  return {id,title:card.querySelector('h2 a')?.textContent.trim()||id};
 }
 async function locate(card){const r=data(card);if(!r)return;await see(r.id,r.title);focus(r.id,true);}
 let scanPending=false;
 function scan(){
  if(scanPending)return;
  scanPending=true;
  queueMicrotask(()=>{
   scanPending=false;
   const found=new Set();
   for(const card of catalogue.querySelectorAll('.row')){
    const r=data(card);if(!r)continue;
    found.add(r.id);if(found.size>250)break;
    see(r.id,r.title).catch(()=>{});
    const foot=card.querySelector('.row-foot');
    if(foot&&!foot.querySelector('.public-map-locate')){
     const b=document.createElement('button');b.type='button';b.className='public-map-locate';b.textContent='Map';b.setAttribute('aria-label','Locate '+r.title+' in Akasha Explorer');
     b.addEventListener('click',()=>locate(card).catch(()=>{}));foot.append(b);
    }
   }
   for(const [id,n] of nodes)if(!found.has(id)&&id!==selected){n.remove();nodes.delete(id);records.delete(id);}
   label();
  });
 }
 document.addEventListener('akasha:public-locate-hash',e=>{const hit=[...records].find(([,r])=>r.hash===e.detail);if(hit)focus(hit[0],true);});
 new MutationObserver(scan).observe(catalogue,{childList:true,subtree:true});
 scan();
})();