// Native document transitions preserve links, scroll restoration and downloads.
// The Plenum / FEURAN pair has its own continuous WebGL scene.
(() => {
  const root = document.documentElement;
  const reduced = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  const base = new URL('.', document.currentScript.src);
  const route = url => {
    if (!url) return null;
    const u = new URL(url);
    if (u.origin !== base.origin || !u.pathname.startsWith(base.pathname)) return null;
    return u.pathname.slice(base.pathname.length).replace(/index\.html$/, '');
  };
  const isPortrait = path => path === '' || path === 'feuran.html';
  let clear;

  // Echo two slender cuts of the typeset title. Clone its inline typography
  // so italics and formulae stay aligned even when the title wraps on a phone.
  function accent(title, reverse, duration) {
    if (!title) return;
    const box = title.getBoundingClientRect();
    if (box.bottom < 0 || box.top > innerHeight || !box.height) return;
    const y = Math.min(1, Math.max(0, (box.top + box.height/2) / innerHeight));
    const delay = duration * (.39 + .30*(reverse ? 1-y : y));
    const line = Math.min(1, parseFloat(getComputedStyle(title).lineHeight) / box.height);
    const source = [...title.childNodes];
    title.classList.add('passage-title');
    const strips = [.36, .69].map((offset, i) => {
      const copy = document.createElement('span');
      copy.className = 'passage-echo';
      copy.inert = true;
      copy.setAttribute('aria-hidden','true');
      copy.append(...source.map(node => node.cloneNode(true)));
      copy.querySelectorAll('[id]').forEach(el => el.removeAttribute('id'));
      const top = 100 * offset * line;
      const bottom = 100 - top - (i ? 4 : 8) * line;
      copy.style.clipPath = 'inset(' + top + '% 0 ' + bottom + '% 0)';
      copy.style.animation = 'passage-echo ' + (i ? 330 : 410) + 'ms ' +
        (delay+i*105) + 'ms ease-out both';
      title.append(copy);
      return copy;
    });
    return () => {
      for (const strip of strips) strip.remove();
      title.classList.remove('passage-title');
    };
  }

  function enter(event) {
    clear?.();
    const transition = event.viewTransition;
    transition?.ready.catch(()=>{});
    const activation = window.navigation?.activation;
    const from = route(activation?.from?.url || document.referrer);
    const to = route(location.href);
    const reload = activation ? activation.navigationType === 'reload' :
      performance.getEntriesByType('navigation')[0]?.type === 'reload';
    if (reduced.matches || reload || from === null || to === null || from === to ||
        (isPortrait(from) && isPortrait(to)) || root.hasAttribute('data-entrance') ||
        location.hash === '#frontier') {
      transition?.skipTransition();
      return;
    }
    const reverse = activation?.navigationType === 'traverse' &&
      activation.from.index > window.navigation.currentEntry.index;
    const duration = to.startsWith('research/paper-') || to === 'research/papers.html' ? 1560 : 1760;
    root.dataset.passage = reverse ? 'back' : 'forward';
    root.dataset.internalVisit = '';
    root.style.setProperty('--passage-time', duration+'ms');
    let removeAccent, fade, timer;
    const finish = () => {
      if (clear !== finish) return;
      clearTimeout(timer);
      fade?.cancel();
      removeAccent?.();
      delete root.dataset.passage;
      root.style.removeProperty('--passage-time');
      clear = null;
    };
    clear = finish;
    const start = () => {
      if (clear !== finish) return;
      if (!isPortrait(to)) removeAccent = accent(document.querySelector('main h1'), reverse, duration);
    };
    if (transition) {
      transition.ready.then(start, finish);
      transition.finished.then(finish, finish);
    } else {
      // Browsers without cross-document snapshots can fade in the live page.
      fade = document.querySelector('main')?.animate?.([{opacity:.35},{opacity:1}],
        {duration:duration*.78,easing:'cubic-bezier(.22,.5,.23,1)'});
      start();
      timer = setTimeout(finish,duration);
    }
  }
  window.addEventListener('onpagereveal' in window ? 'pagereveal' : 'pageshow', enter);
  window.addEventListener('pagehide',()=>clear?.());
  window.addEventListener('pageswap',event=>{
    event.viewTransition?.ready.catch(()=>{});
    clear?.();
  });
  reduced.addEventListener('change',()=>{ if (reduced.matches) clear?.(); });
})();
