// Keep the original canvas and hit target in place. A transparent dialog
// temporarily gives the moving figure exclusive keyboard and touch input.
export function createSolo(prepare) {
  const root = document.documentElement;
  const wings = document.querySelector('.wing-toggle:not([data-home-theme])');
  const quiet = matchMedia('(prefers-reduced-motion: reduce), (forced-colors: active)');
  const dialog = document.createElement('dialog');
  const poke = document.createElement('button');
  dialog.className = 'solo-view';
  dialog.setAttribute('aria-label', 'FEURAN in flight');
  poke.className = 'solo-poke';
  poke.type = 'button';
  poke.setAttribute('aria-label', 'Tap FEURAN to return to Plenum');
  dialog.append(poke);
  document.body.append(dialog);
  let wake, ripple, elapsed, returning, mix;
  const notify = () => document.dispatchEvent(new Event('feuran-solo'));
  const smooth = v => v * v * v * (10 + v * (6 * v - 15));

  function close() {
    if (!dialog.open) return;
    delete root.dataset.solo;
    root.style.removeProperty('--solo-fade');
    root.style.removeProperty('--solo-delay');
    dialog.close();
    poke.style.removeProperty('transform');
    notify();
  }
  function home() {
    if (returning) return;
    if (root.dataset.solo === 'still') return close();
    returning = true;
    root.style.setProperty('--solo-fade', 1.03 * mix + 's');
    root.style.setProperty('--solo-delay', .68 * mix + 's');
    root.dataset.solo = 'return';
    ripple();
  }
  if (wings) wings.disabled = false;
  wings?.addEventListener('click', () => {
    if (dialog.open || root.hasAttribute('data-flight') ||
        !document.querySelector('main.landing')) return;
    prepare();
    elapsed = mix = 0;
    returning = false;
    root.dataset.solo = wake && !quiet.matches ? 'fly' : 'still';
    notify();
    dialog.showModal();
    if (root.dataset.solo === 'fly') wake();
  });
  poke.addEventListener('click', home);
  dialog.addEventListener('cancel', event => { event.preventDefault(); home(); });
  document.addEventListener('keydown', event => {
    if (dialog.open && event.key === 'Escape') {
      event.preventDefault();
      home();
    }
  });
  window.addEventListener('pagehide', close);
  quiet.addEventListener('change', close);

  return {
    close,
    connect(resume, pulse) { wake = resume; ripple = pulse; },
    disconnect() { close(); wake = ripple = null; },
    get active() { return dialog.open; },
    step(dt) {
      if (!dialog.open || root.dataset.solo === 'still') return;
      elapsed += dt;
      mix = Math.max(0, Math.min(1, mix + dt * (returning ? -1 / 1.93 : 1 / 2.28)));
      if (returning && !mix) close();
    },
    pose(box, w, h) {
      if (!dialog.open || root.dataset.solo === 'still') return box;
      const {sin, cos, PI, exp} = Math;
      const u = smooth(mix);
      const t = elapsed;
      // Two small beats, a rise, then a long glide with a curious tilt.
      const phase = t * (2 * PI / 7.6);
      const flutter = exp(2.6 * (cos(phase - 1.45) - 1));
      const beat = 4 * phase - .26;
      const lift = u * (.047 * sin(2 * phase) + .103 * flutter * sin(beat));
      const depth = u * (.057 * cos(2 * phase) + .123 * flutter * cos(beat));
      const bank = u * (.095 * cos(.83 * t) - .142 * flutter * sin(phase + .53))
        + .12 * sin(PI * u);
      const size = Math.min(.83 * w, .728 * h) * (1 + .032 * cos(.8 * t));
      const width = box.width + (size - box.width) * u;
      const height = width / 1.1;
      const x = w * .5 - (w - size) * .31 * sin(.435 * (t - 2.32));
      const y = h * .5 - (h - size / 1.1) * (.163 * sin(.87 * (t - 2.32)) + .064 * flutter);
      const left = (box.left + box.width / 2) * (1 - u) + x * u - width / 2;
      const top = (box.top + box.height / 2) * (1 - u) + y * u - height / 2
        - Math.min(h * .078, 65) * sin(PI * u);
      // Translate a fixed-size hit area without laying out the page each frame.
      poke.style.transform = 'translate3d(' + left + 'px,' + top + 'px,0) scale(' + width / 100 + ')';
      return {width, height, left, top, bank, lift, depth};
    }
  };
}
