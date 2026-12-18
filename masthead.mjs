import { posix as path } from 'node:path';

const destinations = [
  { label: 'About', page: 'about.html', researchPage: 'research/about.html' },
  { label: 'Research', page: 'research/index.html' }
];

export function masthead(page) {
  const research = page.startsWith('research/');
  const pVersusNP = page === 'research/p-vs-np.html';
  const textOnly = page === 'research/index.html' || pVersusNP;
  const directory = path.dirname(page);
  const href = target => path.relative(directory, target).replace(/(^|\/)index\.html$/, '$1') || './';
  const links = destinations.map(destination => {
    const target = research && destination.researchPage ? destination.researchPage : destination.page;
    let current = '';
    if (target === page) current = ' aria-current="page"';
    return `<a href="${href(target)}"${current}>${destination.label}</a>`;
  });
  const divisionTitle = pVersusNP ? 'P versus NP' : 'Research';
  const divisionTarget = pVersusNP ? 'research/p-vs-np.html' : 'research/index.html';
  const divisionLabel = pVersusNP ? 'Plenum P versus NP' : 'Plenum Research home';
  const division = research ? `<a class="division-name" href="${href(divisionTarget)}" aria-label="${divisionLabel}">${divisionTitle}</a>` : '';
  const knot = `<svg class="brand-knot" aria-hidden="true" focusable="false" width="28" height="28" viewBox="0 0 36 36" fill="none" stroke="currentColor" stroke-width="2.15" stroke-linecap="round"><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(90 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(180 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(270 18 18)"/></svg>`;
  const wings = !research && (page === 'index.html' || page === 'feuran.html') ? `
  <button class="wing-toggle" type="button"${page === 'index.html'
    ? ' data-home-theme aria-label="Light mode" aria-pressed="false" title="Switch to light mode" disabled'
    : ' aria-label="Let FEURAN fly" title="Let FEURAN fly" aria-haspopup="dialog" disabled'}>
    <svg aria-hidden="true" width="24" height="22" viewBox="0 0 28 24" fill="none" stroke="currentColor" stroke-width="1.55" stroke-linecap="round" stroke-linejoin="round">
      <ellipse cx="14" cy="5" rx="4" ry="1.65"/>
      <path d="M13.9 19C13 11 8 12 1.8 7.2c.6 4 2.4 7 6.7 8.3M5 14c1.2 3.8 4 5.6 7 6.2"/>
      <path d="M14.1 19C15 11 20 12 26.2 7.2c-.6 4-2.4 7-6.7 8.3M23 14c-1.2 3.8-4 5.6-7 6.2"/>
    </svg>
  </button>` : '';
  return `<header class="mast">
  <div class="identity"><a class="brand" href="${href('index.html')}" aria-label="Plenum home">${textOnly ? '' : knot}<span class="brand-word">Plenum</span></a>${division}</div>
  <nav aria-label="Main navigation">${links.join('')}</nav>${wings}
</header>`;
}
