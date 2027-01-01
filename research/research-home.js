(() => {
  'use strict';
  const ribbon=document.querySelector('.branching');
  function draw(canvas){
    const w=canvas.clientWidth,h=canvas.clientHeight;
    if(!w||!h)return;
    const d=Math.min(2,Math.max(1.5,devicePixelRatio||1));
    canvas.width=Math.ceil(w*d);canvas.height=Math.ceil(h*d);
    const c=canvas.getContext('2d');c.scale(d,d);
    c.fillStyle=document.documentElement.dataset.theme==='light'?'#171817':'#f5f5f0';
    c.textAlign='center';c.textBaseline='middle';
    const step=5,n=Math.floor(w/step),m=Math.floor(h/(step*1.48));
    c.font='8px monospace';
    for(let j=0;j<m;j++)for(let i=0;i<n;i++){
      const u=i/n,v=(j-m/2)/m;
      const s=Math.sin(2*Math.PI*u+.1),z=v-s*.24;
      const height=.058+.35*Math.sin(u*Math.PI)**2;
      const v1=z/height;if(Math.abs(v1)>1)continue;
      const strength=(.62+.38*Math.cos(v1*13-u*4))*(.75+.25*Math.cos(u*21+v1))*Math.sin(u*Math.PI);
      c.globalAlpha=.15+.82*strength;
      c.fillText('..:+==*#%@'[Math.round(Math.min(1,strength)*9)],(i+.5)*step,(j+.7)*step*1.48);
    }
  }
  let pending;
  function resize(){
    cancelAnimationFrame(pending);pending=requestAnimationFrame(()=>draw(ribbon));
  }
  const monitor=new ResizeObserver(resize);
  monitor.observe(ribbon);
  new MutationObserver(resize).observe(document.documentElement,{attributes:true,attributeFilter:['data-theme']});resize();

  const dialog=document.querySelector('#find-papers'),input=dialog.querySelector('input');
  const button=document.querySelector('.find-toggle'),results=dialog.querySelector('ol'),counter=dialog.querySelector('[role=status]');
  const normalize=s=>s.toLowerCase().normalize('NFKD').replace(/\p{M}/gu,'').replace(/[^\p{N}\p{L}]+/gu,' ').trim();
  const changed=()=>document.dispatchEvent(new Event('research-search'));
  document.querySelector('.recent').addEventListener('research-index',event=>{
    const items=event.detail.map(p=>({
      ...p,terms:normalize([p.title,p.label,p.date,p.body.textContent].join(' ')),heading:normalize(p.title)
    })).sort((a,b)=>b.published.localeCompare(a.published));
    function find(){
      const q=normalize(input.value),terms=q.split(' ');
      const matches=items.filter(p=>terms.every(t=>p.terms.includes(t)));
      if(q)matches.sort((a,b)=>Number(b.heading.includes(q))-Number(a.heading.includes(q)));
      results.replaceChildren();
      counter.textContent=matches.length+' '+(matches.length===1?'publication':'publications');
      for(const p of matches){
        const row=document.createElement('li'),a=document.createElement('a'),title=document.createElement('span'),time=document.createElement('time');
        a.href=p.href;title.textContent=p.title;
        time.dateTime=p.published;time.textContent=p.date;
        a.append(title,time);row.append(a);results.append(row);
      }
      if(!matches.length){
        const msg=document.createElement('li');msg.className='no-match';
        msg.textContent='No papers found. Try a shorter phrase or a different topic.';results.append(msg);
      }
      results.scrollTop=0;
    }
    function open(){
      if(dialog.open)return;
      input.value='';find();dialog.showModal();input.focus({preventScroll:true});changed();
    }
    button.hidden=false;
    button.addEventListener('click',open);
    input.addEventListener('input',find);
    input.addEventListener('keydown',e=>{
      if(e.key==='Enter'){e.preventDefault();results.querySelector('a')?.click()}
    });
    dialog.addEventListener('keydown',e=>{
      if(e.key==='Escape'){e.preventDefault();dialog.close();return}
      if(!['ArrowDown','ArrowUp'].includes(e.key))return;
      e.preventDefault();
      const options=[input,...results.querySelectorAll('a')];
      const i=options.indexOf(document.activeElement);
      options[Math.max(0,Math.min(options.length-1,i+(e.key==='ArrowDown'?1:-1)))].focus();
    });
    dialog.addEventListener('click',e=>{if(e.target===dialog)dialog.close()});
    dialog.addEventListener('close',()=>{changed();button.focus({preventScroll:true})});
    document.addEventListener('keydown',e=>{
      if((e.metaKey||e.ctrlKey)&&e.key.toLowerCase()==='k'){e.preventDefault();open()}
    });
  },{once:true});
})();
