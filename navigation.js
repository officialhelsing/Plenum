// Leave all clicks, focus, downloads, scroll restoration and history to the browser.
(() => {
  const root = document.documentElement;
  const quiet = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  let active;
  function settled(transition) {
    if (!transition || active !== transition) return;
    active = undefined;
    delete root.dataset.traverse;
    document.dispatchEvent(new Event('plenum-settled'));
  }
  // The destination paints at full opacity. Only the outgoing snapshot fades.
  // Defer starting the live 3D artwork until the browser releases the snapshot.
  addEventListener('pagereveal', event => {
    const transition = event.viewTransition;
    if (!transition) return;
    transition.ready.catch(() => {});
    if (quiet.matches || location.hash === '#frontier' || root.hasAttribute('data-entrance')) {
      transition.skipTransition();
      return;
    }
    root.classList.remove('page-arrival');
    active = transition;
    root.dataset.traverse = '';
    const finish = () => settled(transition);
    transition.finished.then(finish, finish);
  });
  addEventListener('pageswap', event => {
    event.viewTransition?.ready.catch(() => {});
    active?.skipTransition();
  });
  addEventListener('pagehide', () => {
    active = undefined;
    delete root.dataset.traverse;
  });
  quiet.addEventListener('change', () => { if (quiet.matches) active?.skipTransition(); });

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
