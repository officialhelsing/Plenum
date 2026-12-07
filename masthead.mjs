import { posix as path } from 'node:path';

const destinations = [
  { label: 'About', page: 'about.html', researchPage: 'research/about.html' },
  { label: 'Research', page: 'research/index.html' }
];

export function masthead(page) {
  const research = page.startsWith('research/');
  const directory = path.dirname(page);
  const href = target => path.relative(directory, target).replace(/(^|\/)index\.html$/, '$1') || './';
  let section = page;
  if (page === 'index.html') section = 'about.html';
  const links = destinations.map(destination => {
    const target = research && destination.researchPage ? destination.researchPage : destination.page;
    let current = '';
    if (target === page) current = ' aria-current="page"';
    else if (target === section) current = ' aria-current="location"';
    return `<a href="${href(target)}"${current}>${destination.label}</a>`;
  });
  const division = research ? `<a class="division-name" href="${href('research/index.html')}" aria-label="Plenum Research home">Research</a>` : '';
  const knot = `<svg class="brand-knot" aria-hidden="true" focusable="false" width="28" height="28" viewBox="0 0 36 36" fill="none" stroke="currentColor" stroke-width="2.15" stroke-linecap="round"><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(90 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(180 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(270 18 18)"/></svg>`;
  return `<header class="mast">
  <div class="identity"><a class="brand" href="${href('index.html')}" aria-label="Plenum home">${knot}<span class="brand-word">Plenum</span></a>${division}</div>
  <nav aria-label="Main navigation">${links.join('')}</nav>
  <button class="theme-toggle" type="button" aria-label="Dark mode" aria-pressed="true" hidden>
    <svg aria-hidden="true" focusable="false" width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round">
      <path class="moon" d="M20 14.2A8.4 8.4 0 0 1 9.8 4a8.3 8.3 0 1 0 10.2 10.2Z"/>
      <g class="sun"><circle cx="12" cy="12" r="3.8"/><path d="M12 2.2v2.1m0 15.4v2.1M2.2 12h2.1m15.4 0h2.1M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/></g>
    </svg>
  </button>
</header>`;
}
