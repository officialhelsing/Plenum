(() => {
  const link = document.querySelector('.frontier-link');
  const view = document.querySelector('#frontier-art').content.firstElementChild.cloneNode(true);
  let loading = false;
  let timer;
  let fade;

  async function show() {
    if (loading || view.open) return;
    loading = true;
    document.body.append(view);
    try {
      await view.querySelector('img').decode();
      document.body.style.setProperty('--frontier-gutter', (innerWidth - document.documentElement.clientWidth) + 'px');
      view.showModal();
      timer = window.setTimeout(dismiss, 3000);
    } catch {
      view.remove();
      view.replaceChildren(document.querySelector('#frontier-art').content.querySelector('img').cloneNode(true));
    } finally {
      loading = false;
    }
  }

  function dismiss() {
    if (!view.open || fade) return;
    clearTimeout(timer);
    if (matchMedia('(prefers-reduced-motion: reduce)').matches) {
      view.close();
      return;
    }
    fade = view.animate([{opacity: 1}, {opacity: 0}], {duration: 800, easing: 'ease-in-out', fill: 'forwards'});
    fade.onfinish = () => view.close();
  }

  link.addEventListener('click', event => {
    if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    show();
  });
  link.setAttribute('aria-haspopup', 'dialog');
  view.addEventListener('click', dismiss);
  view.addEventListener('cancel', event => { event.preventDefault(); dismiss(); });
  view.addEventListener('close', () => {
    clearTimeout(timer);
    document.body.style.removeProperty('--frontier-gutter');
    fade?.cancel();
    fade = null;
  });
  if (location.hash === '#frontier') {
    history.replaceState(history.state, '', location.pathname + location.search);
    show();
  }
})();
