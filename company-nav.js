/* Canonical sibling project roots; preserve query and fragment. */
(() => {
  for (const a of document.querySelectorAll('a[href]')) {
    const url = new URL(a.href, document.baseURI);
    if (url.origin !== location.origin) continue;
    if (/^\/Plenum\/plum\/?(?:index\.html)?$/i.test(url.pathname)) url.pathname = '/Plum/';
    else if (/^\/Plenum\/suprastition\/?(?:index\.html)?$/i.test(url.pathname)) url.pathname = '/Suprastition/';
    else continue;
    a.href = url.href;
  }
})();
(() => {
  for (const menu of document.querySelectorAll('.company-nav')) {
    const list = menu.querySelector('ul');
    const summary = menu.querySelector('summary');
    if (!list || !summary) continue;
    let dialog;
    const sortLinks = () => {
      if (!menu.open && !dialog?.open) return;
      const range = document.createRange();
      const rows = Array.from(list.children).flatMap((row, index) => {
        const link = row.firstElementChild;
        if (link?.tagName !== 'A') return [];
        range.selectNodeContents(link);
        return [{row, index, width: range.getBoundingClientRect().width}];
      });
      if (rows.some(x => x.width <= 0)) return;
      const sorted = [...rows].sort((a, b) => b.width - a.width || a.index - b.index);
      const fixed = Array.from(list.children).filter(row => row.firstElementChild?.tagName !== 'A');
      const order = [...sorted.map(x => x.row), ...fixed];
      if (order.every((row, i) => row === list.children[i])) return;
      const focused = list.contains(document.activeElement) ? document.activeElement : null;
      const top = list.scrollTop;
      list.append(...order);
      list.scrollTop = top;
      focused?.focus({preventScroll:true});
    };
    if (typeof HTMLDialogElement !== 'undefined' && typeof HTMLDialogElement.prototype.showModal === 'function') {
      dialog = document.createElement('dialog');
      dialog.className = 'company-menu-dialog';
      dialog.setAttribute('aria-label', 'Site menu');
      const panel = document.createElement('nav');
      panel.className = 'company-menu-panel';
      panel.setAttribute('aria-label', 'Main navigation');
      const close = document.createElement('button');
      close.type = 'button';
      close.className = 'company-menu-close';
      close.textContent = summary.textContent.trim();
      close.setAttribute('aria-label', 'Close menu');
      panel.append(close);
      dialog.append(panel);
      document.body.append(dialog);
      summary.setAttribute('aria-haspopup','dialog');
      const align = () => {
        const bounds = summary.getBoundingClientRect();
        const root = document.documentElement;
        const right = getComputedStyle(summary).direction !== 'rtl';
        dialog.style.setProperty('--menu-edge', Math.max(0, right ? root.clientWidth - bounds.right : bounds.left) + 'px');
        dialog.style.setProperty('--menu-top', Math.max(0, bounds.top) + 'px');
      };
      const reopen = e => {
        e.preventDefault();
        if (dialog.open) return;
        align();
        const scroller = document.scrollingElement;
        const y = scroller?.scrollTop ?? 0;
        panel.append(list);
        dialog.showModal();
        dialog.scrollTop = 0;
        close.focus({preventScroll:true});
        sortLinks();
        if (scroller && scroller.scrollTop !== y) scroller.scrollTop = y;
      };
      summary.addEventListener('click', reopen);
      close.addEventListener('click', () => dialog.close());
      dialog.addEventListener('close', () => {
        menu.append(list);
        menu.open = false;
        summary.focus({preventScroll:true});
      });
      window.addEventListener('resize', () => { if (dialog.open) align(); });
      window.addEventListener('pagehide', () => { if (dialog.open) dialog.close(); });
    }
    menu.addEventListener('toggle', sortLinks);
    document.fonts?.ready.then(sortLinks);
    document.addEventListener('click', e => { if (menu.open && !menu.contains(e.target)) menu.open = false; });
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape' && menu.open) { menu.open = false; summary.focus(); }
    });
  }
})();
