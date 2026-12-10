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
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const duration = 650;
  const swapAt = 280;
  copy.style.setProperty('--line-duration', duration + 'ms');
  let previous;
  let remaining;
  let visible = false;
  let timer;

  function show([heading, text]) {
    title.textContent = heading;
    question.textContent = text;
    previous = heading;
  }

  function open() {
    // The markup supplies the opening pair. Shuffle only the other 19 at first.
    show(lines[0]);
    remaining = lines.slice(1);
    schedule();
  }

  function showNext() {
    // Avoid an immediate repeat when a new round starts.
    if (!remaining.length) remaining = lines.slice();
    const skip = remaining.findIndex(([heading]) => heading === previous);
    const choices = remaining.length - (skip < 0 ? 0 : 1);
    let index = Math.floor(Math.random() * choices);
    if (skip >= 0 && index >= skip) index++;
    show(remaining.splice(index, 1)[0]);
  }

  function captureText() {
    title.dataset.echo = title.textContent;
    question.dataset.echo = question.textContent;
  }

  function schedule() {
    clearTimeout(timer);
    copy.classList.remove('is-shifting');
    if (!reduced.matches && visible && !document.hidden) timer = setTimeout(advance, 8000);
  }

  function advance() {
    const selection = window.getSelection();
    if (selection?.containsNode(copy, true) && !selection.isCollapsed) return schedule();
    captureText();
    copy.classList.add('is-shifting');
    timer = setTimeout(() => {
      showNext();
      // Let a few strips of the previous line linger across the cut.
      const echo = 85;
      timer = setTimeout(() => {
        captureText();
        timer = setTimeout(schedule, duration - swapAt - echo);
      }, echo);
    }, swapAt);
  }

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
  document.addEventListener('visibilitychange', schedule);
  reduced.addEventListener('change', schedule);
})();
