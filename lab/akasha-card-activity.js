;(() => {
 'use strict';
 const root=document.querySelector('#akasha-simulation'), catalogue=document.querySelector('#card-grid'), map=document.querySelector('#public-agent-map');
 if(!root||!catalogue||!map||!window.crypto?.subtle)return;
 function allocation(input) {
 const rows=[...input].sort((a,b)=>Number(b.flagship)-Number(a.flagship) || b.difficulty-a.difficulty || a.id.localeCompare(b.id));
 return rows.map((r,i)=>({...r,agents:i<3?[80000,60000,50000][i]:i<9?30000-(i-3)*3600:9000+((i*977)%2001)}));
}
 const enc=new TextEncoder(), number=new Intl.NumberFormat('en-US'), svgNS='http://www.w3.org/2000/svg';
 const toggle=root.querySelector('[data-sim-toggle]'), panel=root.querySelector('[data-sim-panel]'), pause=root.querySelector('[data-sim-pause]'), step=root.querySelector('[data-sim-step]'), cards=root.querySelector('[data-sim-cards]'), feed=root.querySelector('[data-sim-feed]'), caption=root.querySelector('[data-sim-caption]'), count=root.querySelector('[data-sim-count]');
 const reduce=matchMedia('(prefers-reduced-motion: reduce)'), desktop=matchMedia('(min-width: 52rem)'), points=new Map(), incidents=new Map(), cardValues=new Map();
 const stamp=Object.create(null), previews=new Map();
 const verified=feed.querySelector('[data-verified-event]');
 let sourceSignature='';
 let currentJob=null;
 let active=false, paused=reduce.matches, rows=[], signature='', seq=0, cursor=0, interval, busy=false, last='';
 const seed='akashk-demo-v2|'+(crypto.randomUUID?.()||Date.now());
 const types=['Job queued','Proof branching','Checking','Sample receipt recorded'];
 const stageTags=['Queued','Working','Checking','Receipt'];
 const cardSlots=4;
 const elem=(tag,value,cls)=>{const n=document.createElement(tag);if(value!==undefined)n.textContent=value;if(cls)n.className=cls;return n;};
 async function digest(kind,data){const buf=await crypto.subtle.digest(kind,enc.encode(data));return Array.from(new Uint8Array(buf),v=>v.toString(16).padStart(2,'0')).join('');}
 function showReportedAgents(){
  const reported=new Map();
  for(const card of catalogue.querySelectorAll('.row:not([hidden])')){
   const source=card.querySelector('.agent-count[data-reported]');
   const link=card.querySelector('h2 a');
   const id=source?.dataset.problem, n=Number(source?.dataset.reported);
   if(!link||!id||!(/^[A-Za-z0-9_.-]{1,500}$/.test(id))||!Number.isSafeInteger(n)||n<1)continue;
   reported.set(id,{id,n,title:link.textContent.trim()||id});
  }
  const next=[...reported.values()].sort((a,b)=>b.n-a.n||a.id.localeCompare(b.id));
  const sig=JSON.stringify(next);
  if(sig===sourceSignature)return;
  sourceSignature=sig;
  feed.querySelectorAll('[data-source-event]').forEach(row=>row.remove());
  const frag=document.createDocumentFragment();
  for(const item of next){
   const row=elem('li'), title=elem('a',item.title,'sim-event-title');
   row.dataset.sourceEvent='';
   title.href='https://lefttosolve.com/p/'+encodeURIComponent(item.id);
   const source=elem('a','Open source problem','sim-hash');
   source.href=title.href;
   row.append(elem('span','Reported','sim-badge'),title,elem('small',number.format(item.n)+' active '+(item.n===1?'agent':'agents')+' reported by Left to Solve'),source);
   frag.append(row);
  }
  if(verified)verified.after(frag);else feed.prepend(frag);
 }
 function scan(){
  showReportedAgents();
  const next=new Map();
  for(const c of catalogue.querySelectorAll('.row:not([hidden])')){
   const id=c.querySelector('[data-problem]')?.dataset.problem, link=c.querySelector('h2 a');
   if(!id||!link||!(/^[A-Za-z0-9_.-]{1,500}$/.test(id)))continue;
   const value=c.querySelector('.rank')?.textContent.match(/(\d+(?:\.\d+)?)\s*\/\s*100/);
   next.set(id,{id,title:link.textContent.trim()||id,flagship:c.id==='flagship',difficulty:value?+value[1]:0,card:c});
   if(next.size===100)break;
  }
  const sorted=allocation([...next.values()]);
  syncPreviews(sorted);
  const sig=JSON.stringify(sorted.map(({card,...row})=>row));
  if(sig===signature)return;
  signature=sig;rows=sorted;cursor=0;cardValues.clear();
  const frag=document.createDocumentFragment();
  for(const r of rows){
   const item=elem('li'), a=elem('a',r.title);a.href='https://lefttosolve.com/p/'+encodeURIComponent(r.id);
   const name=elem('h4');name.append(a);const stats=elem('strong',number.format(r.agents));const label=elem('span',' sim agents','sim-qualifier');const activity=elem('small',number.format(incidents.get(r.id)||0)+' simulated events');
   item.append(name,stats,label,activity);frag.append(item);cardValues.set(r.id,{item,activity});
  }
  cards.replaceChildren(frag);
  caption.textContent=rows.length?rows.length+' real catalogue entries with simulated allocations. Counts are not Left to Solve agent counts.':'Waiting for problem entries from the real catalogue.';
 }
 function syncPreviews(sorted){
  for(const [id,item] of previews){
   if(!sorted.some(r=>r.id===id&&r.card===item.card)){item.card.removeAttribute('data-card-sample');item.count.remove();item.trace.remove();previews.delete(id);}
  }
  for(const r of sorted){
   const real=r.card.querySelector('.agent-count'), block=r.card.querySelector('.trace-block');
   if(!real||!block)continue;
   let view=previews.get(r.id);
   if(!view){
    const count=elem('span',undefined,'agent-count preview-agent-count'), trace=elem('details',undefined,'preview-agent-trace');
    const head=elem('summary',undefined,'preview-card-workhead'), problemHash=elem('code','Awaiting problem hash','preview-card-problem-hash'), list=elem('ol',undefined,'preview-card-hashes');
    problemHash.setAttribute('aria-label','Stable problem hash');head.append(problemHash);
    list.setAttribute('aria-label','Four sample compute hashes');
    const hashes=Array.from({length:4},()=>elem('code','Awaiting sample hash','preview-card-hash'));
    for(const hash of hashes){const line=elem('li');line.append(hash);list.append(line);}
    trace.open=desktop.matches;trace.append(head,list);trace.title='Sample compute hashes';
    count.dataset.cardPreview='';trace.dataset.cardPreview='';
    count.title='Simulated agent count';
    real.before(count);block.prepend(trace);
    r.card.setAttribute('data-card-sample','');
    view={card:r.card,count,trace,hashes,problemHash,slots:Array(cardSlots).fill(null),version:0};
    previews.set(r.id,view);
    const current=view;
    void problemIdentity(r.id).then(value=>{
     if(previews.get(r.id)!==current)return;
     current.problemHash.title='0x'+value;
     current.problemHash.textContent='0x'+value;
    }).catch(()=>{if(previews.get(r.id)===current)current.problemHash.textContent='Problem hash unavailable';});
    setCardHashes(r.id,view,0);
   }
   const value='#Agents '+number.format(r.agents);
   if(view.count.textContent!==value&&view.base!==r.agents)view.count.textContent=value;
   view.base=r.agents;
  }
 }
 function problemIdentity(id){
  let hash=points.get(id);
  if(!hash){hash=digest('SHA-384','plenum.akasha.problem-agent/1\0'+id);points.set(id,hash);}
  return hash;
 }
 function cardPayload(id,slot,job){
  return ['akashk.sample-compute.v1',seed,id,slot,job].join('|');
 }
 function setCardHashes(id,view,tick){
  let changed=false;
  view.hashes.forEach((_,slot)=>{
   const job=Math.floor((tick+slot*2)/(cardSlots*2));
   if(view.slots[slot]?.job===job)return;
   changed=true;
   view.slots[slot]={job,value:digest('SHA-256',cardPayload(id,slot,job)).catch(()=>null)};
  });
  if(!changed)return;
  const version=++view.version;
  void Promise.all(view.slots.map(x=>x.value)).then(values=>{
   if(values.some(value=>!value))throw Error('Sample hash unavailable');
   if(previews.get(id)!==view||view.version!==version)return;
   view.hashes.forEach((hash,i)=>{hash.textContent='0x'+values[i];});
  }).catch(()=>{if(previews.get(id)===view&&view.version===version)view.hashes.forEach(hash=>{if(hash.textContent==='Awaiting sample hash')hash.textContent='Sample hash unavailable';});});
 }
 function drawPulse(hash){
  const node=map.querySelector('[data-map-identity="'+hash+'"] .public-map-point');
  if(!node||reduce.matches)return;
  const pulse=document.createElementNS(svgNS,'circle');
  for(const a of ['cx','cy'])pulse.setAttribute(a,node.getAttribute(a));
  pulse.setAttribute('r','8');pulse.setAttribute('class','sim-map-pulse');pulse.setAttribute('aria-hidden','true');
  node.parentElement.append(pulse);
  setTimeout(()=>pulse.remove(),1200);
 }
 async function tick(force=false){
  if(!active||(!force&&(paused||document.hidden))||!rows.length||busy)return;
  busy=true;
  try{
   if(!currentJob||seq%types.length===0){
    let r=rows[cursor++%rows.length];
    if(rows.length>1&&r.id===last)r=rows[cursor++%rows.length];
    last=r.id;
    currentJob=r;
   }
   const r=currentJob,n=++seq,phase=(n-1)%types.length,type=types[phase];
   const [tx,nodeId]=await Promise.all([
    digest('SHA-256',seed+'|transaction|'+r.id+'|'+Math.ceil(n/types.length)),
    problemIdentity(r.id)
   ]);
   if(!active)return;
   let rank=0;
   for(const [id,preview] of previews){
    const offset=(Number.parseInt(tx.slice(0,4),16)+rank++*37)%119-59;
    preview.count.textContent='#Agents '+number.format(preview.base+offset);
    setCardHashes(id,preview,n+rank);
   }
   const current=(incidents.get(r.id)||0)+1;incidents.set(r.id,current);
   const card=cardValues.get(r.id);if(card){
    card.activity.textContent=number.format(current)+' simulated events';
    if(!reduce.matches){const version=(stamp[r.id]||0)+1;stamp[r.id]=version;card.item.classList.add('sim-pulse-card');setTimeout(()=>{if(stamp[r.id]===version)card.item.classList.remove('sim-pulse-card')},950);}
   }
   const row=elem('li'), title=elem('span',r.title,'sim-event-title'), badge=elem('span',stageTags[phase],'sim-badge');
   badge.title='Sample job stage';
   const hash=elem('code','0x'+tx,'sim-hash');hash.title='Simulated transaction hash: 0x'+tx;
   const kind=elem('small','Job '+number.format(Math.ceil(n/types.length)));
   kind.title=type;
   row.dataset.simEvent='';
   row.append(badge,title,kind,hash);feed.prepend(row);
   const samples=feed.querySelectorAll('[data-sim-event]');
   if(samples.length>9)samples[samples.length-1].remove();
   count.textContent=number.format(n)+' simulated events this session';
  }finally{busy=false;}
 }
 function refresh(){
  clearInterval(interval);
  pause.textContent=paused?'Resume':'Pause';
  if(active&&!paused){void tick();interval=setInterval(tick,850);}
 }
 function setMode(value,persist=true){
  active=value;panel.hidden=!active;toggle.textContent=active?'Hide preview':'Show preview';
  feed.querySelectorAll('[data-sim-event]').forEach(row=>row.hidden=!active);
  toggle.setAttribute('aria-pressed',String(active));
  document.querySelector('#akasha-public')?.toggleAttribute('data-simulation-active',active);
  document.querySelector('#catalogue')?.toggleAttribute('data-catalogue-preview',active);
  const url=new URL(location.href);if(persist){url.searchParams.set('mode',active?'simulation':'verified');history.replaceState(history.state,'',url);}
  if(active)scan();else {syncPreviews([]);map.querySelectorAll('.sim-map-pulse').forEach(e=>e.remove());}
  refresh();
 }
 toggle.addEventListener('click',()=>setMode(!active));
 pause.addEventListener('click',()=>{paused=!paused;refresh()});
 step.addEventListener('click',()=>{void tick(true)});
 reduce.addEventListener('change',()=>{paused=reduce.matches;refresh()});
 new MutationObserver(records=>{if(records.every(record=>record.target.closest?.('[data-card-preview]')))return;if(active){scan();if(!seq)void tick();}else showReportedAgents();}).observe(catalogue,{childList:true,subtree:true});
 document.addEventListener('visibilitychange',()=>{if(active&&!document.hidden){scan();refresh();}});
 const mode=new URL(location.href).searchParams.get('mode');
 setMode(mode!=='verified',false);
})();
