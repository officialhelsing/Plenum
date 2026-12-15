/* Build-time navigation and editorial furniture shared by the static editions. */
export const arrow = '<svg class="pointer" width="24" height="20" viewBox="0 0 24 20" fill="none" stroke="currentColor" stroke-width="1.25" aria-hidden="true"><path d="M1 10h21m-7-7 7 7-7 7"/></svg>';
export const motionButton = `<button type="button" class="instrument form-play" aria-label="Pause motion" hidden><svg class="pause" width="16" height="16" viewBox="0 0 16 16" fill="currentColor" aria-hidden="true"><path d="M4 2h2v12H4zM10 2h2v12h-2z"/><path d="M4 2l10 6L4 14z"/></svg></button>`;

export function formNavigation(form, forms) {
  const i = forms.indexOf(form);
  const previous = forms[(i-1+forms.length)%forms.length];
  const next = forms[(i+1)%forms.length];
  return `<nav class="form-steps" aria-label="Browse forms">
    <a class="instrument rewind" href="${previous.id}.html" aria-label="Previous form, ${previous.name}" title="${previous.name}">${arrow}</a>
    ${motionButton}
    <a class="instrument forward" href="${next.id}.html" aria-label="Next form, ${next.name}" title="${next.name}">${arrow}</a>
    <a class="atlas-link" href="gallery.html#${form.id}">All forms</a>
  </nav>`;
}

export function gallery(forms) {
  return `<main class="shell gallery" id="main">
    <header class="archive-head">
      <div><h1>Mathematical forms</h1></div>
      <a class="atlas-link" href="./">Back to Research</a>
    </header>
    <div class="form-index">
      ${forms.map(({id,name}, i) => `<a class="study" href="${id}.html" id="${id}">
        <picture><source type="image/webp" media="screen" data-plate="forms/${id}" srcset="forms/${id}-dark.webp">
        <img src="forms/${id}-dark.webp" width="1080" height="900" alt="" loading="${i<3?'eager':'lazy'}"></picture>
        <span>${name}</span>
      </a>`).join('\n')}
    </div>
  </main>`;
}

export function readingNav() {
  const sections = [['gap','The gap'], ['monographs','The Meta'], ['strategy','Our strategy'], ['argument','The argument'], ['next','The next test'], ['sources','Foundations']];
  return `<nav class="contents" aria-label="On this page">
      <details open>
        <summary>Contents<span class="chapter-name"></span></summary>
        <div class="chapter-links">${sections.map(([id,title]) =>
          `<a href="#${id}">${title}</a>`).join('')}</div>
      </details>
    </nav>`;
}
