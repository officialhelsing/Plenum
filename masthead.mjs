const routes = [
  ['SUPRASTITION', 'suprastition/'],
  ['THESEUS', 'theseus/'],
  ['BASLSK', 'baslsk/'],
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
  const menuRoutes = [...routes, ['Research', 'research/']];
  const links = menuRoutes.map(([label, target]) => {
    const active = current === target ? ' aria-current="page"' : '';
    const title = /^(ALCHMY|AKASHK|KASH|THESEUS)$/.test(label)
      ? `<span class="menu-wordmark menu-wordmark-${label.toLowerCase()}">${label}</span>` : label;
    return `<li><a href="${root}${target}"${active} data-menu-brand="${label.toLowerCase()}">${title}</a></li>`;
  }).join('');
  return `<details class="company-nav"><summary>Menu</summary><ul>${links}</ul></details>`;
}

export function researchMasthead(route) {
  const identity = '<div class="identity"><a class="brand" href="../" aria-label="Plenum Research · Plenum home"><span class="brand-word">Plenum <i class="brand-division brand-division-research">Research</i></span></a></div>';
  const menu = companyMenu('research/' + route);
  return `<header class="mast">${identity}<nav class="fleet-navigation" aria-label="Main navigation">${menu}</nav></header>`;
}
