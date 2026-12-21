;(() => {
 'use strict';
 const root=document.querySelector('#akasha-simulation'), catalogue=document.querySelector('#card-grid'), map=document.querySelector('#public-agent-map');
 if(!root||!catalogue||!map||!window.crypto?.subtle)return;
 function allocation(input) {
 const rows=[...input].sort((a,b)=>b.difficulty-a.difficulty || Number(b.flagship)-Number(a.flagship) || a.id.localeCompare(b.id));
 return rows.map((r,i)=>({...r,agents:i<3?[84000,60000,50000][i]:i<9?30000-(i-3)*3600:8000+((i*977)%2001)}));
}
 const enc=new TextEncoder(), number=new Intl.NumberFormat('en-US'), svgNS='http://www.w3.org/2000/svg';
 const toggle=root.querySelector('[data-sim-toggle]'), panel=root.querySelector('[data-sim-panel]'), pause=root.querySelector('[data-sim-pause]'), step=root.querySelector('[data-sim-step]'), cards=root.querySelector('[data-sim-cards]'), feed=root.querySelector('[data-sim-feed]'), caption=root.querySelector('[data-sim-caption]'), count=root.querySelector('[data-sim-count]');
 const reduce=matchMedia('(prefers-reduced-motion: reduce)'), points=new Map(), incidents=new Map(), cardValues=new Map();
 const stamp=Object.create(null);
 let active=false, paused=reduce.matches, rows=[], signature='', seq=0, cursor=0, interval, busy=false, last='';
 const seed='akashk-demo-v1';
 const types=['Candidate submitted','Check queued','Fixture verified','Checkpoint recorded'];
 const elem=(tag,value,cls)=>{const n=document.createElement(tag);if(value!==undefined)n.textContent=value;if(cls)n.className=cls;return n;};
 async function digest(kind,data){const buf=await crypto.subtle.digest(kind,enc.encode(data));return Array.from(new Uint8Array(buf),v=>v.toString(16).padStart(2,'0')).join('');}
 function scan(){
  const next=new Map();
  for(const c of catalogue.querySelectorAll('.row:not([hidden])')){
   const id=c.querySelector('[data-problem]')?.dataset.problem, link=c.querySelector('h2 a');
   if(!id||!link||!(/^[A-Za-z0-9_.-]{1,500}$/.test(id)))continue;
   const value=c.querySelector('.rank')?.textContent.match(/(\d+(?:\.\d+)?)\s*\/\s*100/);
   next.set(id,{id,title:link.textContent.trim()||id,flagship:c.id==='flagship',difficulty:value?+value[1]:0});
   if(next.size===100)break;
  }
  const sorted=allocation([...next.values()]), sig=JSON.stringify(sorted);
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
 function drawPulse(hash){
  const node=map.querySelector('[data-map-identity="'+hash+'"] .public-map-point');
  if(!node||reduce.matches)return;
  const pulse=document.createElementNS(svgNS,'circle');
  for(const a of ['cx','cy'])pulse.setAttribute(a,node.getAttribute(a));
  pulse.setAttribute('r','8');pulse.setAttribute('class','sim-map-pulse');pulse.setAttribute('aria-hidden','true');
  map.append(pulse);
  setTimeout(()=>pulse.remove(),1200);
 }
 async function tick(force=false){
  if(!active||(!force&&(paused||document.hidden))||!rows.length||busy)return;
  busy=true;
  try{
   let r=(seq%4===0&&rows.length>3)?rows[Math.floor(seq/4)%3]:rows[cursor++%rows.length];
   if(rows.length>1&&r.id===last)r=rows[cursor++%rows.length];
   last=r.id;
   const n=++seq,type=types[(n-1)%types.length];
   const [tx,nodeId]=await Promise.all([
    digest('SHA-256',seed+'|transaction|'+r.id+'|'+n+'|'+type),
    points.get(r.id)||digest('SHA-384','plenum.akasha.problem-agent/1\0'+r.id)
   ]);
   if(!active)return;
   points.set(r.id,nodeId);
   const current=(incidents.get(r.id)||0)+1;incidents.set(r.id,current);
   const card=cardValues.get(r.id);if(card){
    card.activity.textContent=number.format(current)+' simulated events';
    if(!reduce.matches){const version=(stamp[r.id]||0)+1;stamp[r.id]=version;card.item.classList.add('sim-pulse-card');setTimeout(()=>{if(stamp[r.id]===version)card.item.classList.remove('sim-pulse-card')},950);}
   }
   const row=elem('li'), title=elem('span',r.title,'sim-event-title'), badge=elem('span','SIM','sim-badge');
   const hash=elem('code','0x'+tx,'sim-hash');hash.title='Simulated transaction hash: 0x'+tx;
   const kind=elem('small',type+' · event '+number.format(n));
   row.append(badge,title,kind,hash);feed.prepend(row);while(feed.childElementCount>9)feed.lastElementChild.remove();
   count.textContent=number.format(n)+' simulated events this session';drawPulse(nodeId);
  }finally{busy=false;}
 }
 function refresh(){
  clearInterval(interval);
  pause.textContent=paused?'Resume':'Pause';
  if(active&&!paused){void tick();interval=setInterval(tick,850);}
 }
 function setMode(value){
  active=value;panel.hidden=!active;toggle.textContent=active?'Exit simulation':'Run simulation';
  toggle.setAttribute('aria-pressed',String(active));
  document.querySelector('#akasha-public')?.toggleAttribute('data-simulation-active',active);
  const url=new URL(location.href);if(active)url.searchParams.set('mode','simulation');else url.searchParams.delete('mode');
  history.replaceState(history.state,'',url);
  if(active)scan();else map.querySelectorAll('.sim-map-pulse').forEach(e=>e.remove());
  refresh();
 }
 toggle.addEventListener('click',()=>setMode(!active));
 pause.addEventListener('click',()=>{paused=!paused;refresh()});
 step.addEventListener('click',()=>{void tick(true)});
 reduce.addEventListener('change',()=>{paused=reduce.matches;refresh()});
 new MutationObserver(()=>{if(active){scan();if(!seq)void tick();}}).observe(catalogue,{childList:true,subtree:true});
 document.addEventListener('visibilitychange',()=>{if(active&&!document.hidden){scan();refresh();}});
 if(new URL(location.href).searchParams.get('mode')==='simulation')setMode(true);
})();
