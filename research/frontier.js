(() => {
  const link = document.querySelector('.frontier-link');
  const view = document.querySelector('#frontier-art').content.firstElementChild.cloneNode(true);
  const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)');
  const pixels = document.createElement('canvas');
  pixels.setAttribute('aria-hidden', 'true');
  const resolutions = [24, 32, 48, 40, 72, 96, 80, 144, 192, 288, 480, 720];
  const tiles = Array.from({length: 18 * 24}, () => Math.random());
  let loading = false;
  let timer;
  let frame;
  let level = 0;
  let leaving = false;

  function paintGlitch(ctx, image, step) {
    // Match the rendered portrait's crop throughout the reveal and dismissal.
    const size = resolutions[step];
    const fit = getComputedStyle(image).objectFit === 'cover' ? Math.max : Math.min;
    const scale = size / fit(view.clientWidth, view.clientHeight);
    pixels.width = Math.round(view.clientWidth * scale);
    pixels.height = Math.round(view.clientHeight * scale);
    const {width, height} = pixels;
    const left = Math.floor((width - size) / 2);
    const top = Math.floor((height - size) / 2);
    ctx.fillStyle = '#000';
    ctx.fillRect(0, 0, width, height);
    ctx.drawImage(image, left, top, size, size);

    // Short horizontal tears settle as the picture comes into focus.
    const strength = 1 - step / (resolutions.length - 1);
    for (let band = 0; band < Math.round(7 * strength); band++) {
      const y = top + Math.floor(Math.random() * size);
      const thickness = Math.max(1, Math.round(size * strength * Math.random() * .065));
      const shift = Math.ceil(size * strength * (.02 + Math.random() * .13));
      const x = left + (band % 2 ? shift : -shift);
      ctx.drawImage(pixels, left, y, size, thickness, x, y, size, thickness);
      ctx.fillStyle = band % 2 ? 'rgba(0,220,255,.15)' : 'rgba(255,55,95,.15)';
      ctx.fillRect(x, y, size, thickness);
    }

    // Open the same tiles in reverse on the way back to the page.
    if (step < 6) {
      const w = width / 18;
      const h = height / 24;
      tiles.forEach((threshold, i) => {
        if (threshold > (step + 1) / 7) {
          ctx.clearRect(Math.floor(i % 18 * w), Math.floor(Math.floor(i / 18) * h), Math.ceil(w), Math.ceil(h));
        }
      });
    }
  }

  function transition() {
    cancelAnimationFrame(frame);
    const ctx = pixels.getContext('2d');
    const image = view.querySelector('img');
    const start = performance.now();
    const from = Math.min(level, resolutions.length - 1);
    function render(now) {
      const elapsed = Math.floor(Math.max(0, now - start) / 40);
      const step = leaving ? from - elapsed : elapsed;
      if (!ctx || reducedMotion.matches || step < 0 || step >= resolutions.length) {
        pixels.remove();
        if (leaving) view.close();
        else timer = window.setTimeout(dismiss, 3000);
        return;
      }
      if (step !== level || !pixels.isConnected) {
        paintGlitch(ctx, image, step);
        if (!pixels.isConnected) view.append(pixels);
        level = step;
      }
      frame = requestAnimationFrame(render);
    }
    render(start);
  }

  async function show() {
    if (loading || view.open) return;
    loading = true;
    document.body.append(view);
    try {
      await view.querySelector('img').decode();
      document.body.style.setProperty('--frontier-gutter', (innerWidth - document.documentElement.clientWidth) + 'px');
      view.showModal();
      leaving = false;
      transition();
    } catch {
      view.remove();
      view.replaceChildren(document.querySelector('#frontier-art').content.querySelector('img').cloneNode(true));
    } finally {
      loading = false;
    }
  }

  function dismiss() {
    if (!view.open || leaving) return;
    clearTimeout(timer);
    leaving = true;
    transition();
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
    cancelAnimationFrame(frame);
    pixels.remove();
    document.body.style.removeProperty('--frontier-gutter');
  });
  if (location.hash === '#frontier') {
    history.replaceState(history.state, '', location.pathname + location.search);
    show();
  }
})();
