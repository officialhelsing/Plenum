(() => {
  for (const menu of document.querySelectorAll('.company-nav')) {
    const list = menu.querySelector('ul');
    const summary = menu.querySelector('summary');
    if (!list || !summary) continue;
    const sortLinks = () => {
      if (!menu.open) return;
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
    menu.addEventListener('toggle', sortLinks);
    document.fonts?.ready.then(sortLinks);
    document.addEventListener('click', e => { if (menu.open && !menu.contains(e.target)) menu.open = false; });
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape' && menu.open) { menu.open = false; summary.focus(); }
    });
  }
})();
