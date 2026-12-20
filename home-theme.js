(() => {
  const root = document.documentElement;
  const key = 'plenum-home-theme';

  let light = false;
  try { light = localStorage.getItem(key) === 'light'; } catch {}
  const apply = (home = true) => {
    const lit = light && home;
    if (lit) root.dataset.theme = 'light';
    else delete root.dataset.theme;
    root.style.colorScheme = lit ? 'light' : 'dark';
    const meta=document.querySelector('meta[name="theme-color"]'); if(meta)meta.content=lit?'#fff':'#000000';
  };
  apply();
  document.addEventListener('plenum-feuran', () => apply(false));
  document.addEventListener('plenum-home', () => apply());
  document.addEventListener('DOMContentLoaded', () => {
    const button = document.querySelector('[data-home-theme]');
    if (!button) return;
    const sync = () => {
      const label = light ? 'Switch to dark mode' : 'Switch to light mode';
      button.title = label;
      if (button.classList.contains('company-nav-theme')) {
        button.textContent = label;
        button.setAttribute('aria-label', label);
      }
      else button.setAttribute('aria-pressed', String(light));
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
