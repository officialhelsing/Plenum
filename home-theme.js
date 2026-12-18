(() => {
  const root = document.documentElement;
  const key = 'plenum-home-theme';
  let light = false;
  try { light = localStorage.getItem(key) === 'light'; } catch {}
  const apply = () => {
    if (light) root.dataset.theme = 'light';
    else delete root.dataset.theme;
    root.style.colorScheme = light ? 'light' : 'dark';
    document.querySelector('meta[name="theme-color"]').content = light ? '#ffffff' : '#000000';
  };
  apply();
  document.addEventListener('DOMContentLoaded', () => {
    const button = document.querySelector('[data-home-theme]');
    if (!button) return;
    const sync = () => {
      button.setAttribute('aria-pressed', String(light));
      button.title = light ? 'Switch to dark mode' : 'Switch to light mode';
    };
    sync();
    button.disabled = false;
    button.addEventListener('click', () => {
      light = !light;
      try { localStorage.setItem(key, light ? 'light' : 'dark'); } catch {}
      apply();
      sync();
    });
  }, {once:true});
})();
