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
    delete root.dataset.preparing;
    delete root.dataset.traverse;
  }
  function release(run) {
    if (run !== current) return;
    current = undefined;
    delete root.dataset.preparing;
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
    if (vt) root.dataset.preparing = '';
    root.dataset.traverse = vt ? (back ? 'back' : 'next') : 'direct';
    const finish = () => release(run);
    function watch() {
      if (current !== run) return;
      const main = document.querySelector('body > main');
      const fade = main?.getAnimations().find(a => a.animationName === 'enter-page');
      if (!fade) return finish();
      fade.finished.then(finish, finish);
      if (!vt) return;
      // Keep the old frame intact while Chrome rasterizes the new viewport.
      // A missed frame during setup should not advance the dissolve.
      const start = performance.now();
      let last, count = 0;
      requestAnimationFrame(function check(timestamp) {
        if (current !== run) return;
        const now = performance.now();
        count = last && now - last <= 34 && now - timestamp <= 32 ? count + 1 : 0;
        last = now;
        if (count < 3 && now - start < 130) return requestAnimationFrame(check);
        delete root.dataset.preparing;
      });
    }
    if (vt) vt.ready.then(watch, finish);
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
  // Touch browsers can defer :active until the finger has lifted.
  let pressed;
  function clearPress() {
    pressed?.removeAttribute('data-pressed');
    pressed = undefined;
  }
  document.addEventListener('pointerdown', event => {
    if (!event.isPrimary || event.button !== 0) return;
    clearPress();
    pressed = event.target.closest?.('.mast a, a.button, a.problem-link, a.finding-link');
    pressed?.setAttribute('data-pressed','');
  }, {passive:true});
  document.addEventListener('pointercancel', clearPress, {passive:true});
  document.addEventListener('pointerup', () => {
    const previous = pressed;
    if (previous) requestAnimationFrame(() => { if (pressed === previous) clearPress(); });
  }, {passive:true});
  addEventListener('pagehide', clearPress);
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
