(function startLines() {
  const copy = document.querySelector('.intro-copy');
  if (!copy) {
    document.addEventListener('plenum-home', startLines, {once:true});
    return;
  }
  const title = copy.querySelector('h1');
  const question = copy.querySelector('p');
  const lines = [
    [Array.from(title.childNodes, node => node.nodeName === 'BR' ? '\n' : node.textContent).join(''), question.textContent],
    ['A shadow\nin motion', 'How many dimensions does it take to cast this shadow?'],
    ['Before the\nfirst axiom', 'What must a mind believe before it can prove anything?'],
    ['The first\nexception', 'How long can a false idea look exactly like the truth?'],
    ['A private\nlanguage', 'Would we recognize a proof written for another mind?'],
    ['The long\nway home', 'How far can a straight line travel before it returns?'],
    ['The shape of\nabsence', 'How do you search for what no one knows is missing?'],
    ['A different\nclock', 'What looks still to us because we live too briefly?'],
    ['In the\nmargin', 'Which line of a proof took a lifetime to leave out?'],
    ['An alien\narithmetic', 'Which numbers would a mind without fingers invent first?'],
    ['Two kinds\nof silence', 'How can we tell if a silent machine will ever speak?'],
    ['Outside\nthe frame', 'What did we agree to ignore when we drew the axes?'],
    ['At the\nlimit', 'Can a process end without ever taking a final step?'],
    ['The inward\nturn', 'What happens when the instrument studies itself?'],
    ['One rule\nremoved', 'How many worlds open when parallel lines can meet?'],
    ['Without a\nwitness', 'Does a discovery have a date if no one sees it happen?'],
    ['A single\nbit', 'What is the smallest difference that can change a mind?'],
    ['The other\nside of zero', 'What did we mean by nothing before we could count it?'],
    ['A hidden\ncircle', 'What is a circle doing in the sum of inverse squares?'],
    ['Left to\nitself', 'What does a machine return to when we stop asking?']
  ];
  const duration = 1120;
  const swapAt = 440;
  copy.style.setProperty('--line-duration', duration + 'ms');
  const quiet = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  let visible = false, timer;
  let index = 0;
  // Open on the same line each visit. Shuffle the rest without repetition.
  const order = lines.map((_, i) => i);
  for (let i = order.length-1; i > 1; i--) {
    const j = 1 + Math.floor(Math.random() * i);
    [order[i], order[j]] = [order[j], order[i]];
  }
  function show(at) {
    index = (at + lines.length) % lines.length;
    const [heading, text] = lines[order[index]];
    const [first, last] = heading.split('\n');
    const ending = document.createElement(index === 0 ? 'em' : 'span');
    ending.textContent = last;
    title.replaceChildren(first, '\n', ending);
    question.textContent = text;
  }
  function schedule() {
    clearTimeout(timer);
    copy.classList.remove('is-shifting');
    if (!quiet.matches && copy.isConnected && visible && !document.hidden && !document.documentElement.hasAttribute('data-solo')) {
      timer = setTimeout(advance,8000);
    }
  }
  function advance() {
    const selection = window.getSelection();
    if (selection?.containsNode(copy, true) && !selection.isCollapsed) return schedule();
    if (quiet.matches) return;
    copy.classList.add('is-shifting');
    timer = setTimeout(() => {
      show(index+1);
      timer = setTimeout(schedule, duration-swapAt);
    }, swapAt);
  }
  function open() {
    show(0);
    schedule();
  }
  quiet.addEventListener('change', schedule);

  open();
  document.addEventListener('plenum-home', open);
  window.addEventListener('pageshow', event => {
    if (event.persisted && copy.isConnected) open();
  });
  new IntersectionObserver(([entry]) => {
    visible = entry.isIntersecting;
    schedule();
  }).observe(copy);
  document.addEventListener('feuran-ready', schedule);
  document.addEventListener('feuran-solo', schedule);
  document.addEventListener('visibilitychange', schedule);
})();
