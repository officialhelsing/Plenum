const routes = [
  ['SUPRASTITION', 'suprastition/'],
  ['THESEUS', 'theseus/'],
  ['AKASHK', 'lab/akashk.html'],
  ['ALCHMY', 'lab/alchmy.html'],
  ['Plenum', ''],
  ['KASH', 'lab/kash.html'],
  ['Lab', 'lab/'],
  ['Plum', 'plum/'],
];

export function companyMenu(page) {
  const root = '../'.repeat(page.split('/').length - 1) || './';
  const current = page.replace(/(^|\/)index\.html$/, '$1');
  const menuRoutes = page === 'lab/index.html' ? [...routes, ['Research', 'research/']] : routes;
  const links = menuRoutes.map(([label, target]) => {
    const active = current === target ? ' aria-current="page"' : '';
    return `<li><a href="${root}${target}"${active}>${label}</a></li>`;
  }).join('');
  const theme = '<li class="company-nav-preference"><button type="button" class="company-nav-theme" data-home-theme disabled>Switch to light mode</button></li>';
  return `<details class="company-nav"><summary>MENU</summary><ul>${links}${theme}</ul></details>`;
}

export function researchMasthead(route) {
  const identity = '<div class="identity"><a class="brand" href="../" aria-label="Plenum home"><span class="brand-word">Plenum</span></a><a class="division-name" href="./">Research</a></div>';
  const menu = companyMenu('research/' + route);
  return `<header class="mast">${identity}<nav class="fleet-navigation" aria-label="Main navigation">${menu}</nav></header><script src="../home-theme.js?v=menu-2"></script>`;
}
