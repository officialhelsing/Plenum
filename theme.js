(() => {
  'use strict';
  const toggle = document.querySelector('.theme-toggle');
  const root = document.documentElement;
  const themeKey = 'plenum.theme';
  const colorScheme = document.querySelector('meta[name="color-scheme"]');
  const themeColor = document.querySelector('meta[name="theme-color"]');
  function updateAppearance() {
    const dark = root.dataset.theme !== 'light';
    toggle.setAttribute('aria-pressed', String(dark));
    toggle.title = dark ? 'Switch to light mode' : 'Switch to dark mode';
    colorScheme.content = dark ? 'dark' : 'light';
    themeColor.content = dark ? '#000000' : '#ffffff';
  }
  toggle.addEventListener('click', () => {
    const next = toggle.getAttribute('aria-pressed') === 'true' ? 'light' : 'dark';
    root.dataset.theme = next;
    try { localStorage.setItem(themeKey, next); } catch {}
    updateAppearance();
  });
  function restoreAppearance() {
    try {
      const saved = localStorage.getItem(themeKey);
      if (saved === 'light' || saved === 'dark') root.dataset.theme = saved;
      else delete root.dataset.theme;
    } catch {}
    updateAppearance();
  }
  window.addEventListener('pageshow', restoreAppearance);
  window.addEventListener('storage', event => {
    if (event.key === themeKey || event.key === null) restoreAppearance();
  });
  updateAppearance();
  toggle.hidden = false;
})();
