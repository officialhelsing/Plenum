// The heading keeps its original line box. Each face is measured at the actual
// font weight. The words share a baseline and are never stretched horizontally.
(() => {
  'use strict';
  const title = document.getElementById('institution-title');
  const intro = document.querySelector('.company-intro');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const pieces = [...title.children];
  const canvas = document.createElement('canvas').getContext('2d');
  const faces = [
    {"family":"MI bodoni-moda","weight":500,"style":"normal","spacing":-0.058},
    {"family":"MI cormorant-garamond","weight":600,"style":"italic","spacing":-0.04},
    {"family":"MI fraunces","weight":800,"style":"normal","spacing":-0.062},
    {"family":"MI instrument-serif","weight":400,"style":"normal","spacing":-0.035},
    {"family":"MI dm-sans","weight":500,"style":"normal","spacing":-0.065},
    {"family":"MI space-grotesk","weight":700,"style":"normal","spacing":-0.066},
    {"family":"MI ibm-plex-mono","weight":500,"style":"normal","spacing":-0.08},
    {"family":"MI barlow-condensed","weight":600,"style":"normal","spacing":-0.029},
    {"family":"MI archivo-black","weight":400,"style":"normal","spacing":-0.068},
    {"family":"MI alegreya","weight":700,"style":"italic","spacing":-0.036},
    {"family":"MI unbounded","weight":400,"style":"normal","spacing":-0.058},
    {"family":"MI josefin-sans","weight":400,"style":"normal","spacing":-0.06},
    {"family":"MI syne","weight":700,"style":"normal","spacing":-0.061},
    {"family":"MI spectral","weight":400,"style":"italic","spacing":-0.062},
    {"family":"MI bitter","weight":700,"style":"normal","spacing":-0.053}
  ];
  const shuffled = items => {
    const copy = items.slice();
    for (let i=copy.length-1; i>0; i--) {
      const j = Math.floor(Math.random()*(i+1));
      [copy[i],copy[j]] = [copy[j],copy[i]];
    }
    return copy;
  };
  const captions = [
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
  const sentence=document.createElement('span');
  intro.dataset.opening=sentence.textContent=captions[0];
  intro.replaceChildren(sentence);
  let available = [], pair = [null,null], orders = [[],[]];
  let quoteOrder = [], lastQuote = 0;
  function layout() {
    if (!pair[0]) return;
    const em = parseFloat(getComputedStyle(title).fontSize);
    // Matching x-heights makes an italic serif readable alongside a bold grotesque.
    const runs = pieces.map((el,i)=>{
      const {family,weight,style} = pair[i];
      const spacing=pair[i].spacing+.023;
      canvas.font = style+' '+weight+' 100px "'+family+'"';
      const x = canvas.measureText('x').actualBoundingBoxAscent;
      const cap = canvas.measureText('M').actualBoundingBoxAscent;
      const size = em*1.135/(cap+x);
      const text = el.textContent;
      const m = canvas.measureText(text);
      return {family,weight,style,size,spacing,cap:cap*size,
        left:-m.actualBoundingBoxLeft*size,
        width:(m.actualBoundingBoxLeft+m.actualBoundingBoxRight+spacing*100*(text.length-1))*size};
    });
    const gap = em*.054;
    const scale = Math.min(1,(title.clientWidth-em*.09)/(runs[0].width+runs[1].width+gap));
    if (!(scale>0)) return;
    let left = em*.022;
    runs.forEach((run,i)=>{
      const el = pieces[i];
      el.dataset.face = run.family;
      Object.assign(el.style,{fontFamily:'"'+run.family+'"',fontWeight:run.weight,fontStyle:run.style,
        letterSpacing:run.spacing+'em',fontSize:run.size*100*scale+'px',
        marginLeft:(left-run.left*scale)+'px'});
      left = gap*scale;
      // Keep the ink-to-ink space independent of side bearings and tracking.
      if (i===0) left += run.width*scale-el.getBoundingClientRect().width;
    });
  }
  function deal() {
    if (!orders[0].length) {
      const order = prev => {
        const list = shuffled(available);
        if (list[0]===prev) list.push(list.shift());
        return list;
      };
      orders[0]=order(pair[0]);
      orders[1]=order(pair[1]);
      // A rotation of the second permutation avoids a matched pair without
      // dropping any face from either word's cycle.
      for (let n=0;n<available.length;n++) {
        if (orders[1][0]!==pair[1] && orders[1].every((f,i)=>f!==orders[0][i])) break;
        orders[1].push(orders[1].shift());
      }
      if (orders[1][0]===pair[1] || orders[1].some((f,i)=>f===orders[0][i])) {
        orders[1]=orders[0].slice();
        do { orders[1].push(orders[1].shift()); } while (orders[1][0]===pair[1]);
      }
    }
    pair = orders.map(q=>q.shift());
    title.classList.add('typeset');
    layout();
  }
  function setQuote() {
    if (!quoteOrder.length) {
      quoteOrder=shuffled(captions.map((_,i)=>i));
      if (quoteOrder[0]===lastQuote) quoteOrder.push(quoteOrder.shift());
    }
    lastQuote=quoteOrder.shift();
    sentence.textContent=captions[lastQuote];
  }
  const view = new Set();
  function clock(element,period,perform) {
    let timer, mid, end;
    function stop() {
      clearTimeout(timer);clearTimeout(mid);clearTimeout(end);
      timer=mid=end=null;
      element.classList.remove('changing','revealing');
    }
    function start() {
      if (document.hidden || reduced.matches || !view.has(element)) { stop();return; }
      if (timer!=null) return;
      timer=setTimeout(()=>{
        timer=null;
        if (document.hidden || reduced.matches || !view.has(element)) return;
        const isTitle=element===title;
        const selection=getSelection();
        if ((!isTitle || available.length>=2) && (selection.isCollapsed || !element.contains(selection.anchorNode))) {
          element.classList.add('changing');
          mid=setTimeout(()=>{
            perform();
            if(!isTitle) element.classList.add('revealing');
          },isTitle?116:680);
          end=setTimeout(()=>element.classList.remove('changing','revealing'),isTitle?365:1610);
        }
        start();
      },period);
    }
    return start;
  }
  pieces.forEach(el=>el.dataset.ink=el.textContent);
  const titleClock=clock(title,2850,deal);
  const quoteClock=clock(intro,11200,setQuote);
  function sync(){
    if(reduced.matches) {
      title.classList.remove('typeset');
      for(const el of pieces){ el.removeAttribute('style');delete el.dataset.face; }
      pair=[null,null];orders=[[],[]];
      sentence.textContent=captions[0];lastQuote=0;quoteOrder=[];
    }
    titleClock();quoteClock();
  }
  const visibility=new IntersectionObserver(entries=>{
    for(const e of entries) {
      if(e.isIntersecting && e.intersectionRatio>.2) view.add(e.target);
      else view.delete(e.target);
    }
    sync();
  },{threshold:[0,.2]});
  visibility.observe(title);visibility.observe(intro);
  document.addEventListener('visibilitychange',sync);
  reduced.addEventListener('change',sync);
  new ResizeObserver(layout).observe(title);
  // Only offer loaded faces. A failed file must never masquerade as a new cut.
  let requested=false;
  function load(){
    if(requested||reduced.matches) return;
    requested=true;
    Promise.allSettled(faces.map(async face=>{
      const loaded=await document.fonts.load(face.style+' '+face.weight+' 100px "'+face.family+'"','Mathinstinct');
      if(!loaded.length) throw Error('Absent font');
      return face;
    })).then(result=>{available=result.filter(x=>x.status==='fulfilled').map(x=>x.value)});
  }
  reduced.addEventListener('change',load);
  load();
})();
