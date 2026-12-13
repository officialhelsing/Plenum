import { posix as path } from 'node:path';

const destinations = [
  { label: 'About', page: 'about.html', researchPage: 'research/about.html' },
  { label: 'Research', page: 'research/index.html' }
];

export function masthead(page) {
  const research = page.startsWith('research/');
  const directory = path.dirname(page);
  const href = target => path.relative(directory, target).replace(/(^|\/)index\.html$/, '$1') || './';
  const links = destinations.map(destination => {
    const target = research && destination.researchPage ? destination.researchPage : destination.page;
    let current = '';
    if (target === page) current = ' aria-current="page"';
    return `<a href="${href(target)}"${current}>${destination.label}</a>`;
  });
  const division = research ? `<a class="division-name" href="${href('research/index.html')}" aria-label="Plenum Research home">Research</a>` : '';
  const knot = `<svg class="brand-knot" aria-hidden="true" focusable="false" width="28" height="28" viewBox="0 0 36 36" fill="none" stroke="currentColor" stroke-width="2.15" stroke-linecap="round"><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(90 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(180 18 18)"/><path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(270 18 18)"/></svg>`;
  const wings = !research && (page === 'index.html' || page === 'feuran.html') ? `
  <button class="wing-toggle" type="button" aria-label="Let FEURAN fly" title="Let FEURAN fly" aria-haspopup="dialog" disabled>
    <svg aria-hidden="true" width="24" height="22" viewBox="0 0 28 24" fill="none" stroke="currentColor" stroke-width="1.55" stroke-linecap="round" stroke-linejoin="round">
      <ellipse cx="14" cy="5" rx="4" ry="1.65"/>
      <path d="M13.9 19C13 11 8 12 1.8 7.2c.6 4 2.4 7 6.7 8.3M5 14c1.2 3.8 4 5.6 7 6.2"/>
      <path d="M14.1 19C15 11 20 12 26.2 7.2c-.6 4-2.4 7-6.7 8.3M23 14c-1.2 3.8-4 5.6-7 6.2"/>
    </svg>
  </button>` : '';
  return `<header class="mast">
  <div class="identity"><a class="brand" href="${href('index.html')}" aria-label="Plenum home">${knot}<span class="brand-word">Plenum</span></a>${division}</div>
  <nav aria-label="Main navigation">${links.join('')}</nav>${wings}
  <button class="theme-toggle" type="button" aria-label="Dark mode" aria-pressed="true" hidden>
    <svg aria-hidden="true" focusable="false" width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round">
      <path class="moon" d="M20 14.2A8.4 8.4 0 0 1 9.8 4a8.3 8.3 0 1 0 10.2 10.2Z"/>
      <g class="sun"><circle cx="12" cy="12" r="3.8"/><path d="M12 2.2v2.1m0 15.4v2.1M2.2 12h2.1m15.4 0h2.1M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/></g>
    </svg>
  </button>
</header>`;
}
