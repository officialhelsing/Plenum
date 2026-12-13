(() => {
  'use strict';
  const body = document.body;
  const route = body.dataset.route;
  const toggle = document.querySelector('.theme-toggle');
  const root = document.documentElement;
  const themeKey = 'plenum.theme';
  const previews = document.querySelectorAll('source[data-plate]');
  const colorScheme = document.querySelector('meta[name="color-scheme"]');
  const themeColor = document.querySelector('meta[name="theme-color"]');
  function updateAppearance() {
    const dark = root.dataset.theme !== 'light';
    for (const source of previews) {
      const asset = source.dataset.plate + (dark ? '-dark.webp' : '-light.webp');
      if (source.srcset !== asset) source.srcset = asset;
    }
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
  const query = new URLSearchParams(location.search);
  const hash = location.hash;
  if (route === 'index.html' && (hash === '#recent-papers' || query.get('view') === 'dates' || /^#(?:paper-|evidence-|day-)/.test(hash))) {
    location.replace('papers.html' + (hash || '#recent-papers'));
    return;
  }
  const ribbon = document.querySelector('.ribbon');
  if (ribbon) {
    const drawing = ribbon.querySelector('svg');
    const motion = matchMedia('screen and (prefers-reduced-motion: no-preference)');
    let inView = false;
    let started = false;
    drawing.pauseAnimations();
    function syncMotion() {
      const moving = inView && motion.matches && !document.hidden;
      ribbon.classList.toggle('is-moving', moving);
      if (!moving) {
        drawing.pauseAnimations();
        if (!motion.matches) drawing.setCurrentTime(0);
        return;
      }
      if (!started) {
        drawing.setCurrentTime(0);
        for (const strand of drawing.querySelectorAll('animate')) strand.beginElement();
        started = true;
      }
      drawing.unpauseAnimations();
    }
    new IntersectionObserver(([entry]) => {
      inView = entry.isIntersecting;
      syncMotion();
    }).observe(ribbon);
    motion.addEventListener('change', syncMotion);
    document.addEventListener('visibilitychange', syncMotion);
  }
  let previous = null;
  if (route === 'index.html' || route === 'papers.html') {
    try {
      // Keep the previous visit fixed as the reader moves between pages in this tab.
      const key = 'plenum.publications.latest';
      const sessionKey = 'plenum.publications.previous';
      const mostRecent = localStorage.getItem(key);
      if (sessionStorage.getItem(sessionKey + '.release') !== body.dataset.newest) {
        sessionStorage.setItem(sessionKey, mostRecent || '');
        sessionStorage.setItem(sessionKey + '.release', body.dataset.newest);
      }
      previous = sessionStorage.getItem(sessionKey);
      if (!mostRecent || Date.parse(body.dataset.newest) > Date.parse(mostRecent)) localStorage.setItem(key, body.dataset.newest);
    } catch { /* The catalogue also works with browser storage disabled. */ }
  }
  const notice = document.querySelector('.updates');
  const sinceParam = Date.parse(query.get('since') || '');
  const since = Number.isFinite(sinceParam) ? sinceParam : null;
  if (notice && (since !== null || Date.parse(previous) < Date.parse(body.dataset.newest))) {
    const link = notice.querySelector('a');
    link.textContent = since !== null ? 'Showing papers published since your last visit. View all papers' : 'View papers published since your last visit';
    link.href = since !== null ? 'papers.html' : 'papers.html?since=' + encodeURIComponent(previous);
    notice.hidden = false;
  }
  const cite = document.querySelector('.copy-cite');
  if (cite && navigator.clipboard?.writeText) {
    cite.hidden = false;
    cite.addEventListener('click', async () => {
      const text = cite.previousElementSibling.textContent;
      try {
        await navigator.clipboard.writeText(text);
        cite.textContent = 'Copied';
      } catch {
        cite.textContent = 'Select the citation above to copy';
      }
      setTimeout(() => {cite.textContent = 'Copy citation';}, 2200);
    });
  }
  if (route !== 'papers.html') return;
  const input = document.querySelector('#search');
  const count = document.querySelector('.count');
  const empty = document.querySelector('.empty');
  const articles = [...document.querySelectorAll('.record')];
  const normalize = s => s.normalize('NFKD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
  const rows = articles.map(el => ({el, text:normalize(el.textContent), date:Date.parse(el.dataset.published)}));
  function saveParam(name, value) {
    const url = new URL(location.href);
    if (value) url.searchParams.set(name, value); else url.searchParams.delete(name);
    try { history.replaceState(null, '', url); } catch { /* Local-file browsers may restrict URL updates. */ }
  }
  const density = document.querySelector('.paper-density');
  function setDensity(mode) {
    document.querySelector('.records').classList.toggle('titles', mode==='index');
    for (const button of density.children) button.setAttribute('aria-pressed', String(button.value===mode));
  }
  for (const button of density.children) {
    button.addEventListener('click', () => {
      setDensity(button.value);
      saveParam('layout',button.value==='index' ? 'index' : '');
    });
  }
  setDensity(query.get('layout')==='index' ? 'index':'abstracts');
  density.hidden=false;
  const order = document.querySelector('.paper-order');
  if (order) {
    const list = document.querySelector('.records');
    const buttons = order.querySelectorAll('button');
    function applyOrder(value) {
      // The server renders newest first, with a stable order for simultaneous releases.
      const sorted = value === 'oldest' ? [...rows].sort((a, b) => a.date - b.date) : rows;
      list.append(...sorted.map(row => row.el));
      for (const button of buttons) button.setAttribute('aria-pressed', String(button.value === value));
    }
    if (query.get('order') === 'oldest') applyOrder('oldest');
    for (const button of buttons) {
      button.addEventListener('click', () => {
        applyOrder(button.value);
        saveParam('order', button.value === 'oldest' ? 'oldest' : '');
      });
    }
    order.hidden = false;
  }
  input.closest('.search').hidden = false;
  input.value = query.get('q') || '';
  function filter() {
    const words = normalize(input.value.trim()).split(/\s+/).filter(Boolean);
    let shown = 0;
    for (const row of rows) {
      row.el.hidden = (since !== null && row.date <= since) || !words.every(word => row.text.includes(word));
      if (!row.el.hidden) shown++;
    }
    count.textContent = (shown === rows.length ? rows.length : shown + ' of ' + rows.length) + (rows.length === 1 ? ' paper' : ' papers');
    empty.hidden = shown !== 0;
  }
  input.addEventListener('input', () => {
    filter();
    saveParam('q', input.value.trim());
  });
  empty.querySelector('button').addEventListener('click', () => {
    if (since !== null) { location.assign('papers.html'); return; }
    input.value = '';
    input.dispatchEvent(new Event('input'));
    input.focus();
  });
  function openBookmark() {
    const target = document.getElementById(location.hash.slice(1));
    if (!target) return;
    if (target.matches('.result,.result *')) setDensity('abstracts');
    const details = target.closest('details');
    if (details) { details.open = true; target.scrollIntoView({block:'start'}); }
  }
  filter();
  openBookmark();
  window.addEventListener('hashchange',openBookmark);
})();
