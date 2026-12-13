// The browser owns document navigation, history, focus and downloads.
(() => {
  const root = document.documentElement;
  const quiet = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  const internal = document.referrer && new URL(document.referrer).origin === location.origin;
  const entry = performance.getEntriesByType('navigation')[0];
  const entering = entry?.type === 'back_forward' || (internal && entry?.type !== 'reload');
  const plain = () => quiet.matches || location.hash === '#frontier' || root.hasAttribute('data-entrance');
  let current;
  function stop() {
    current?.transition?.skipTransition?.();
    current = undefined;
    delete root.dataset.traverse;
  }
  function release(run) {
    if (run !== current) return;
    current = undefined;
    delete root.dataset.traverse;
    document.dispatchEvent(new Event('plenum-settled'));
  }
  function reveal(event) {
    const vt = event.viewTransition;
    vt?.ready.catch(() => {});
    if (plain()) {
      vt?.skipTransition();
      return;
    }
    if (!vt && (!document.body || (!entering && !event.persisted))) return;
    const activation = window.navigation?.activation;
    const back = activation?.navigationType === 'traverse' &&
      activation.from && activation.from.index > window.navigation.currentEntry.index;
    const run = current = {transition:vt};
    root.dataset.traverse = vt ? (back ? 'back' : 'next') : 'direct';
    // Tie cleanup to the actual incoming animation. A fast follow-up link
    // cancels the old run without a timeout or an extra navigation delay.
    const watch = () => {
      if (current !== run) return;
      const content = document.querySelector('body > main');
      const entry = content?.getAnimations().find(a => a.animationName === 'enter-page');
      if (entry) entry.finished.then(() => release(run), () => release(run));
      else release(run);
    };
    if (vt) vt.ready.then(watch, watch);
    else requestAnimationFrame(watch);
  }
  addEventListener('onpagereveal' in window ? 'pagereveal' : 'pageshow', reveal);
  addEventListener('pageswap', event => { event.viewTransition?.ready.catch(() => {}); stop(); });
  addEventListener('pagehide', stop);
  quiet.addEventListener('change', () => {
    if (quiet.matches && current) {
      current.transition?.skipTransition?.();
      release(current);
    }
  });

  // Fetch only linked site documents, never paper downloads or external links.
  const warmed = new Set();
  const site = new URL(document.currentScript.dataset.base, location.href);
  function warm(event) {
    if (navigator.connection?.saveData || warmed.size >= 7) return;
    const anchor = event.target.closest?.('a[href]');
    if (!anchor || anchor.download || anchor.target || event.ctrlKey || event.metaKey) return;
    const url = new URL(anchor.href);
    if (url.origin !== site.origin || !url.pathname.startsWith(site.pathname) ||
        !/(?:\.html|\/)$/.test(url.pathname) || url.pathname === location.pathname ||
        anchor.matches('.feuran,.feuran-return,.frontier-link')) return;
    url.hash = '';
    if (warmed.has(url.href)) return;
    warmed.add(url.href);
    const hint = document.createElement('link');
    hint.rel = 'prefetch';
    hint.as = 'document';
    hint.href = url.href;
    document.head.append(hint);
  }
  for (const type of ['pointerover','focusin','pointerdown']) {
    document.addEventListener(type, warm, {passive:true});
  }
})();
