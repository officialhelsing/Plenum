(() => {
 const by=id=>document.getElementById(id),form=by('filters'),rows=by('results'),more=by('more'),status=by('result-status');
 const keys=['q','field','kind','sort'];let seq=0,next=0,count=0,delay,controller,detailSeq=0,liveSignature=null,liveBusy; const live=by("live-only");
 const ID=/^[A-Za-z0-9_.-]{1,500}$/;
 const OPEN=new Set(['open','unformalized']);
 const source=async(path,args={},signal)=>{
   const url=new URL(path,'https://lefttosolve.com/');
   url.search=new URLSearchParams(args);
   const r=await fetch(url,{signal,credentials:'omit'});
   if(!r.ok)throw Error('Left to Solve is temporarily unavailable.');
   return r.json();
 };
 const api=async(path,args={},signal)=>{
   if(path==='/api/meta')return {counts:(await source('/api/stats',{},signal)).catalog};
   if(path==='/api/work'){
     if(!ID.test(args.id))throw Error('Invalid problem.');
     const p=await source('/api/problems/'+encodeURIComponent(args.id),{},signal);
     if(p.id!==args.id)throw Error('No matching problem.');
     const items=(Array.isArray(p.steps)?p.steps:[]).filter(e=>typeof e.id==='string'&&ID.test(e.id)&&e.id.startsWith(p.id+'.')&&Number.isFinite(Date.parse(e.created_at)))
      .sort((a,b)=>Date.parse(b.created_at)-Date.parse(a.created_at)).slice(0,4)
      .map(e=>({id:e.id,time:e.created_at,label:(e.refuted?'Refuted step · ':e.solved?'Solution recorded for step · ':'Proof branch · ')+e.id.slice(p.id.length+1)}));
     return {id:p.id,liveAgents:Number.isInteger(p.liveAgents)?Math.max(0,p.liveAgents):null,items};
   }
   let {offset=0,liveOnly=false,...q}=args;
   let total=offset,items=[],activeDone=false;
   for(let n=0;n<6&&items.length<100;n++){
     const data=await source('/api/problems',{...q,offset,limit:100},signal);
     const batch=Array.isArray(data.items)?data.items:[];
     total=Number(data.total)||0;
     if(!batch.length){offset=total;break;}
     for(const x of batch){
       offset++;
       const liveAgents=Number.isInteger(x?.liveAgents)?Math.max(0,x.liveAgents):0;
       if(liveOnly&&liveAgents===0){activeDone=true;break;}
       if(!x||typeof x.id!=='string'||!ID.test(x.id)||!OPEN.has(x.kind)||x.solved===true||x.id==='ComplexityTheory.P_ne_NP')continue;
       items.push({id:x.id,title:typeof x.title==='string'?x.title.slice(0,250):x.id,fields:Array.isArray(x.fields)?x.fields.filter(f=>typeof f==='string').slice(0,6):[],kind:x.kind,pending:x.pending===true,level:Number.isFinite(x.level)?x.level:null,liveAgents});
       if(items.length===100)break;
     }
     if(activeDone||offset>=total)break;
   }
   return {items,next:!activeDone&&offset<total?offset:null};
 };
 const node=(tag,text,cls)=>{const a=document.createElement(tag);if(text!=null)a.textContent=text;if(cls)a.className=cls;return a;};
 const safe=id=>typeof id==='string'&&/^[A-Za-z0-9_.-]{1,500}$/.test(id);
 const upstream=id=>'https://lefttosolve.com/p/'+encodeURIComponent(id);
 const num=new Intl.NumberFormat();
 function renderAgents(el){
   const n=el.dataset.reported;
   el.textContent='#Agents '+(n==null?'—':num.format(Number(n)));
   el.title='Active agents reported by Left to Solve';
 }
 const noFormat=kind=>kind==='unformalized';
 const settings=()=>Object.fromEntries(keys.map(k=>[k,form.elements.namedItem(k).value.trim()]).filter(x=>x[1]));
 function selectFilter(k,v){form.elements.namedItem(k).value=v;replacePage();}
 function optionValues(id,values){const box=by(id),seen=new Set([...box.options].map(o=>o.value));for(const v of values){if(!v||seen.has(v)||box.options.length>=100)continue;const o=node('option');o.value=v;box.append(o);seen.add(v);}}
 function putWork(target,packet,id){
   const items=Array.isArray(packet.items)?packet.items.slice(0,4):[];target.replaceChildren();
   if(!items.length){target.append(node('p','No public proof steps recorded.'));return;}
   const list=node('ol');for(const x of items){if(!safe(x.id))continue;const li=node('li');const a=node('a',x.label);a.href=upstream(x.id);const time=node('time');time.dateTime=x.time;const dt=new Date(x.time);if(!isNaN(dt))time.textContent=dt.toLocaleDateString(undefined,{month:'short',day:'numeric'});li.append(a,time);list.append(li);}
   target.append(list);
 }
 const activity=new Map();
 const queue=[];
 let fetching=0;
 const observer=new IntersectionObserver(entries=>{
   for(const e of entries){
     const t=activity.get(e.target);if(!e.isIntersecting||!t)continue;
     observer.unobserve(e.target);queue.push(t);
   }
   pump();
 },{rootMargin:'100px'});
 function pump(){
   while(fetching<4&&queue.length){
     const t=queue.shift();
     if(!t.host.isConnected)continue;
     fetching++;
     api('/api/work',{id:t.id}).then(d=>putWork(t.history,d,t.id))
       .catch(()=>{t.history.textContent='Public proof history is temporarily unavailable.';})
       .finally(()=>{fetching--;pump();});
   }
 }
 function workingLabel(){return node('div','Working','trace-working');}
 function statusBadge(agents){if(Number.isInteger(agents)&&agents>0)return liveBadge(agents);const b=node('span','Open','live open-badge');b.title='Unsolved public listing';return b;}
 function liveBadge(agents){
   const badge=node('span','Live','live');
   badge.title=agents+' active on Left to Solve';
   badge.setAttribute('aria-label','Live on Left to Solve: '+agents);
   return badge;
 }
 function ticker(id,agents){
   const host=node('div',null,'trace-block'),history=node('div','Checking activity…','trace-history');
   host.dataset.id=id;
   if(agents>0)host.append(workingLabel());
   host.append(history);
   const t={id,host,history,items:[],nextCheck:0};
   if(agents>0){activity.set(host,t);observer.observe(host);}
   else history.textContent='No active agents reported.';
   return host;
 }
 function row(x){
   if(!safe(x.id))return document.createDocumentFragment();
   const a=node('article',null,'row'),head=node('div',null,'row-h'),h=node('h2'),title=node('a',x.title||x.id);
   title.href=upstream(x.id);title.title=title.textContent;h.append(title);head.append(h);head.append(statusBadge(x.liveAgents));
   a.append(head);
   const chips=node('div',null,'chips');chips.append(node('span',x.pending?'Proof pending':noFormat(x.kind)?'Needs a Lean statement':'Open problem'));
   for(const [key,value] of x.fields.map(y=>['field',y])){if(!value)continue;const b=node('button',value);b.type='button';b.title=value;b.addEventListener('click',()=>selectFilter(key,value));chips.append(b);}
   a.append(chips,ticker(x.id,x.liveAgents));
   const foot=node('div',null,'row-foot');
   const agents=node('span',null,'agent-count');agents.dataset.problem=x.id;agents.dataset.reported=x.liveAgents;renderAgents(agents);foot.append(agents);
   if(Number.isFinite(x.level))foot.append(node('span','Difficulty '+x.level+'/100','rank'));a.append(foot);
   return a;
 }
 function clearRows(){observer.disconnect();activity.clear();queue.length=0;rows.replaceChildren();}
 async function livePage(){
   const mine=seq,c=controller;if(liveBusy===mine)return;liveBusy=mine;
   const selected=settings(),items=new Map();
   try{
     let offset=0;
     for(let page=0;page<6;page++){
       const result=await api('/api/search',{...selected,sort:'active',offset,liveOnly:true},c.signal);
       if(mine!==seq)return;
       for(const x of result.items)if(x.liveAgents>0)items.set(x.id,x);
       if(result.next==null||result.items.some(x=>!(x.liveAgents>0)))break;
       offset=result.next;
     }
     const order=[...items.values()].sort((a,b)=>selected.sort==='active'
       ? b.liveAgents-a.liveAgents||(b.level??-1)-(a.level??-1)
       : selected.sort==='easiest'?(a.level??101)-(b.level??101):(b.level??-1)-(a.level??-1));
     const signature=JSON.stringify(order.map(x=>[x.id,x.liveAgents,x.level,x.pending]));
     if(signature!==liveSignature){
       if(rows.matches(':focus-within'))return;
       clearRows();liveSignature=signature;
       for(const x of order)rows.append(row(x));
     }
     optionValues('fields',order.flatMap(x=>x.fields));
     status.textContent=order.length?num.format(order.length)+' open problems with agents active on Left to Solve':'No active open problems match these filters.';
   }catch(e){if(mine===seq&&e.name!=='AbortError'){clearRows();liveSignature=null;status.textContent='Live activity temporarily unavailable.';}}
   finally{if(liveBusy===mine)liveBusy=null;}
 }
 async function page(){
   const mine=seq,c=controller,offset=next;
   more.disabled=true;status.textContent=count?'Loading up to 100 more…':'Searching open problems…';
   try{
     const result=await api('/api/search',{...settings(),offset},c.signal);if(mine!==seq)return;
     for(const x of result.items)rows.append(row(x));count+=result.items.length;
     optionValues('fields',result.items.flatMap(x=>x.fields));
     next=result.next;more.hidden=next==null;
     status.textContent=count?num.format(count)+' open problems shown'+(next==null?' · End of results':''):next==null?'No open problems match these filters.':'No unsolved entries in this batch. Load more to continue.';
   }catch(e){if(mine!==seq||e.name==='AbortError')return;status.textContent=e.message;more.hidden=false;}
   finally{if(mine===seq)more.disabled=false;}
 }
 const flagship=by('flagship'), flagshipId='ComplexityTheory.P_ne_NP';
 let flagshipPending=false;
 function flagshipStatus(n){
   const block=flagship.querySelector('.trace-block'),head=flagship.querySelector('.row-h');
   const tally=flagship.querySelector('.agent-count');
   if(Number.isInteger(n))tally.dataset.reported=n;else delete tally.dataset.reported;
   renderAgents(tally);
   head.querySelector('.live')?.remove();block.querySelector('.trace-working')?.remove();
   head.append(statusBadge(n));if(n>0){block.prepend(workingLabel());}
 }
 async function refreshFlagship(){
   if(flagshipPending||flagship.hidden||document.hidden||by('catalogue').hidden)return;
   flagshipPending=true;
   const history=flagship.querySelector('.trace-history');
   try{
     const packet=await api('/api/work',{id:flagshipId});
     if(packet.id!==flagshipId||!Number.isInteger(packet.liveAgents))throw Error('Activity unavailable');
     flagshipStatus(packet.liveAgents);
     putWork(history,packet,flagshipId);
   }catch{flagshipStatus(null);history.textContent='Public proof history is temporarily unavailable.';}
   finally{flagshipPending=false;}
 }
 function replacePage(){
   clearTimeout(delay);controller?.abort();controller=new AbortController();seq++;count=0;next=0;clearRows();liveSignature=null;more.hidden=true;
   const params=new URLSearchParams(settings());const mode=new URLSearchParams(location.search).get('mode');if(mode==='verified'||mode==='simulation')params.set('mode',mode);if(live.checked)params.set('view','live');history.replaceState(history.state,'',location.pathname+(params.size?'?'+params:'')+location.hash);
   for(const b of document.querySelectorAll('[data-kind]'))b.setAttribute('aria-pressed',String(b.dataset.kind===by('kind').value&&(b.dataset.kind!==''||!live.checked)));
   by('flagship').hidden=['q','field','kind'].some(k=>form.elements.namedItem(k).value.trim());
   if(live.checked){status.textContent='Checking live activity.';livePage();}else page();refreshFlagship();
 }
 const params=new URLSearchParams(location.search);for(const k of keys)if(params.has(k))form.elements.namedItem(k).value=params.get(k);
 live.checked=params.get('view')==='live'&&!by('query').value;
 live.addEventListener('change',()=>{if(live.checked)by('sort').value='hardest';replacePage();});
 form.addEventListener('submit',e=>{e.preventDefault();if(by('query').value.trim())live.checked=false;replacePage();});
 for(const input of [by('query'),by('field')])input.addEventListener('input',()=>{clearTimeout(delay);if(input===by('query')&&input.value.trim())live.checked=false;delay=setTimeout(replacePage,250);});
 for(const select of form.querySelectorAll('select'))select.addEventListener('change',()=>{if(select===by('sort')&&['famous','prize'].includes(select.value))live.checked=false;replacePage();});
 for(const b of document.querySelectorAll('[data-kind]'))b.addEventListener('click',()=>{if(b.dataset.kind==='')live.checked=false;selectFilter('kind',b.dataset.kind);});
 more.addEventListener('click',()=>{if(next!=null)page();});
 by('card-grid').addEventListener('click',e=>{
   if(e.defaultPrevented||e.button!==0||e.metaKey||e.ctrlKey||e.shiftKey||e.altKey||getSelection()?.toString())return;
   if(!(e.target instanceof Element)||e.target.closest('a,button,input,select,label,details'))return;
   const link=e.target.closest('.row')?.querySelector('h2 a');if(link)location.assign(link.href);
 });
 setInterval(()=>{if(live.checked&&!document.hidden){livePage();refreshFlagship();}},60000);
 api('/api/meta',{}).then(d=>{const total=(Number(d.counts?.open)||0)+(Number(d.counts?.unformalized)||0);if(total)by('scope').textContent=num.format(total)+' open-category records';for(const b of document.querySelectorAll('[data-kind]'))if(b.dataset.kind&&Number.isInteger(d.counts?.[b.dataset.kind]))b.textContent+=' · '+num.format(d.counts[b.dataset.kind]);}).catch(()=>{});
 replacePage();
})();
