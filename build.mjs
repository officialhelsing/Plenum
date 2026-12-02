import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { ribbonArtwork } from './method.mjs';

const root = path.dirname(fileURLToPath(import.meta.url));
const siteURL = 'https://officialhelsing.github.io/PlenumResearch/';
const records = JSON.parse(fs.readFileSync(path.join(root, 'catalogue.json'), 'utf8'));
const cofactorSupplement = JSON.parse(fs.readFileSync(path.join(root,'cofactor-supplement.json'),'utf8'));
const ids = new Set();
const pdfs = new Set();
const publicFields = new Set(['id','title','published','pdf','pages','model','result','evidence','files','homeSummary','figure','anchorDigest','archivePdf','supplementFor']);
function escape(value) {
  return String(value).replace(/[&<>"']/g, c => ({'&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;'}[c]));
}
function checkPath(relative, pattern) {
  if (!pattern.test(relative) || !fs.statSync(path.join(root, relative)).isFile()) throw new Error('Missing or invalid publication file: ' + relative);
}
for (const rec of [...records,cofactorSupplement]) {
  if (Object.keys(rec).some(key => !publicFields.has(key))) throw new Error('Unexpected public catalogue field: ' + rec.id);
  if (rec.figure && Object.keys(rec.figure).some(key => !['image','caption','alt','sourcePage','filters'].includes(key))) throw new Error('Unexpected public figure field: ' + rec.id);
  if (!/^[a-z0-9]+(?:-[a-z0-9]+)*$/.test(rec.id) || ids.has(rec.id) || pdfs.has(rec.pdf)) throw new Error('Duplicate or invalid record: ' + rec.id);
  ids.add(rec.id);
  pdfs.add(rec.pdf);
  checkPath(rec.pdf, /^papers\/[A-Za-z0-9_-]+\.pdf$/);
  if (rec.archivePdf) checkPath(rec.archivePdf, /^papers\/[A-Za-z0-9_-]+\.pdf$/);
  if (rec.figure) {
    checkPath(rec.figure.image, /^[A-Za-z0-9_-]+\.(?:png|webp|jpg)$/);
    if (!rec.figure.alt || !rec.figure.caption || !Number.isInteger(rec.figure.sourcePage) || rec.figure.sourcePage < 1 || rec.figure.sourcePage > rec.pages) throw new Error('Invalid publication figure: ' + rec.id);
  }
  if (!rec.title?.trim() || !rec.result?.trim() || !Number.isInteger(rec.pages) || rec.pages < 1 ||
      !/T.*(?:Z|[+-]\d{2}:\d{2})$/.test(rec.published) || !Number.isFinite(Date.parse(rec.published))) throw new Error('Incomplete publication: ' + rec.id);
  if (!Array.isArray(rec.files) || (rec.files.length && !rec.evidence?.trim())) throw new Error('Incomplete evidence: ' + rec.id);
  if (rec.model != null && rec.model !== 'GPT-6.2 Astra Extra High') throw new Error('Unapproved public model label: ' + rec.id);
  if (/\bLean\b/i.test(rec.evidence || '') && !rec.files.some(name => name.endsWith('.lean'))) throw new Error('Missing direct Lean source: ' + rec.id);
  if (rec.anchorDigest && !/^[0-9a-f]{64}$/.test(rec.anchorDigest)) throw new Error('Invalid bookmark digest: ' + rec.id);
  for (const name of rec.files) {
    if (!/^[A-Za-z0-9][A-Za-z0-9._-]*$/.test(name)) throw new Error('Invalid supplement name');
    checkPath('proofs/' + rec.id + '/' + name, /^proofs\/[^/]+\/[^/]+$/);
  }
  rec.digest = createHash('sha256').update(fs.readFileSync(path.join(root, rec.pdf))).digest('hex');
}
if (!records.length) throw new Error('At least one paper is required.');
const homeSelection = records.filter(rec => rec.homeSummary);
records.sort((a, b) => Date.parse(b.published) - Date.parse(a.published) || a.id.localeCompare(b.id));

const dates = new Intl.DateTimeFormat('en-GB',{timeZone:'America/New_York',day:'numeric',month:'long',year:'numeric'});
const shortDates = new Intl.DateTimeFormat('en-GB',{timeZone:'America/New_York',day:'numeric',month:'short',year:'numeric'});
const times = new Intl.DateTimeFormat('en-US',{timeZone:'America/New_York',hour:'numeric',minute:'2-digit',second:'2-digit',timeZoneName:'short'});
const localDay = new Intl.DateTimeFormat('sv-SE',{timeZone:'America/New_York',year:'numeric',month:'2-digit',day:'2-digit'});
const d = rec => new Date(rec.published);
const time = (rec, short=false) => `<time datetime="${escape(rec.published)}">${(short?shortDates:dates).format(d(rec))}</time>`;
const paperId = rec => 'paper-' + rec.id;
const permalink = rec => paperId(rec) + '.html';
const displayTitle = rec => escape(rec.title).replaceAll('Erdős-Straus','<span class="equation-name">Erdős-Straus</span>');
function nav(route, file, label, inSection = false) {
  const current = route === file ? 'page' : inSection ? 'location' : '';
  return `<a href="${file}"${current ? ' aria-current="' + current + '"' : ''}>${label}</a>`;
}
const latest = records[0];
function shell(route,title,description,main,publication=null) {
  const inResearch = route === 'research.html' || route === 'papers.html' || Boolean(publication);
  const section = inResearch ? 'Research' : route === 'cyber.html' ? 'Cyber' : '';
  return `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="color-scheme" content="dark">
  <meta name="theme-color" content="#000000">
  <style>
    :where(html) { color-scheme: dark; background: #000; }
    :where(html[data-theme="light"]) { color-scheme: light; background: #fff; }
  </style>
  <script>
    const root = document.documentElement;
    root.classList.add('js');
    try {
      if (localStorage.getItem('plenum.theme') === 'light') {
        root.dataset.theme = 'light';
        document.querySelector('meta[name="color-scheme"]').content = 'light';
        document.querySelector('meta[name="theme-color"]').content = '#ffffff';
      }
    } catch {}
    const entry = performance.getEntriesByType('navigation')[0];
    const internal = document.referrer && new URL(document.referrer).origin === location.origin;
    if (entry?.type === 'reload' || (entry?.type !== 'back_forward' && !internal)) {
      root.classList.add('page-arrival');
      function revealImage(event) {
        if (event.target instanceof HTMLImageElement) event.target.classList.add('image-ready');
      }
      document.addEventListener('load', revealImage, true);
      document.addEventListener('error', revealImage, true);
    }
  </script>
  <title>${escape(title)}</title>
  <meta name="description" content="${escape(description)}">
  <meta property="og:type" content="${publication?'article':'website'}">
  ${publication?`<meta name="citation_title" content="${escape(publication.title)}">
  <meta name="citation_publication_date" content="${localDay.format(d(publication)).replaceAll('-','/')}">
  <meta name="citation_pdf_url" content="${siteURL}${escape(publication.pdf)}">`:''}
  <meta property="og:site_name" content="Plenum">
  <meta property="og:title" content="${escape(title)}">
  <meta property="og:description" content="${escape(description)}">
  <meta property="og:url" content="${siteURL}${route==='index.html'?'':route}">
  <meta property="og:image" content="${siteURL}plenum-preview-v1.jpg?v=inquiry">
  <meta property="og:image:type" content="image/jpeg">
  <meta property="og:image:width" content="1200">
  <meta property="og:image:height" content="630">
  <meta property="og:image:alt" content="Fine black paths spreading from a common point on a white field.">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:image" content="${siteURL}plenum-preview-v1.jpg?v=inquiry">
  <meta name="twitter:image:alt" content="Fine black paths spreading from a common point on a white field.">
  <link rel="icon" href="plenum-icon.png?v=knot-1" type="image/png" sizes="180x180">
  <link rel="icon" href="plenum-mark.svg?v=knot-1" type="image/svg+xml" sizes="any">
  <link rel="apple-touch-icon" href="plenum-icon.png?v=knot-1" sizes="180x180">
  <link rel="stylesheet" href="journal.css?v=plenum-areas-1">
  <script defer src="journal.js?v=plenum-areas-1"></script>
  <script defer src="starfield.js?v=oled-1"></script>
</head>
<body data-route="${route}" data-newest="${escape(latest.published)}">
  <canvas id="starfield" aria-hidden="true"></canvas>
  <a class="skip" href="#main">Skip to content</a>
  <header class="mast shell">
    <div class="identity"><a class="brand" href="index.html" aria-label="Plenum home"><img src="plenum-lockup.svg?v=knot-1" width="103" height="30" alt="Plenum"></a>
      ${section ? `<a class="division-name" href="${section.toLowerCase()}.html">${section}</a>` : ''}
    </div>
    <nav aria-label="Main navigation">${nav(route,'research.html','Research',inResearch)}${nav(route,'cyber.html','Cyber')}${nav(route,'about.html','Company')}</nav>
      <button type="button" class="theme-toggle" aria-label="Dark mode" aria-pressed="true" hidden>
        <svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true" focusable="false">
          <path class="moon" d="M20 14.2A8.4 8.4 0 0 1 9.8 4a8.3 8.3 0 1 0 10.2 10.2Z"/>
          <g class="sun"><circle cx="12" cy="12" r="3.8"/><path d="M12 2.2v2.1m0 15.4v2.1M2.2 12h2.1m15.4 0h2.1M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/></g>
        </svg>
      </button>
  </header>
  ${main}
</body>
</html>
`;
}
const pageLabel = rec => rec.pages + (rec.pages===1?' page':' pages');
const pdfLink = (rec, label, cls='') => `<a class="${cls}" href="${escape(rec.pdf)}" aria-label="${label}: ${escape(rec.title)}">${label}</a>`;
function figure(rec) {
  const fig=rec.figure;
  return `<figure class="filter-plate">
    <a class="plate-source" href="${escape(rec.pdf)}#page=${fig.sourcePage}"><img src="${escape(fig.image)}" alt="${escape(fig.alt)}" width="1000" height="1000"><span class="plate-caption">${escape(fig.caption)}</span></a>
    <figcaption>
      ${fig.filters?`<details class="figure-key"><summary>Read the figure</summary><p>Each ring is one filter. Dark sectors mark its primes. The list starts with the innermost ring.</p><ol>${fig.filters.map(row=>`<li>${row.map(escape).join(', ')}</li>`).join('')}</ol></details>`:''}
    </figcaption>
  </figure>`;
}
function home() {
  return shell('index.html','Plenum','Plenum builds products in mathematical research and cybersecurity.',`
  <main id="main" class="shell">
    <section class="plenum-intro" aria-labelledby="plenum-title">
      <div><h1 id="plenum-title">Plenum</h1>
        <p class="division-intro">An autonomous superintelligence company building products in mathematical research and cybersecurity.</p></div>
      <div class="hero-knot" aria-hidden="true"></div>
    </section>
    <nav class="areas" aria-label="Product areas">
      <a href="research.html"><span class="area-name">Research</span><span class="area-summary">Mathematical papers, formal proofs and reproducible computations.</span><span class="area-arrow" aria-hidden="true">→</span></a>
      <a href="cyber.html"><span class="area-name">Cyber</span><span class="area-summary">Defensive security for teams that build and distribute software.</span><span class="area-arrow" aria-hidden="true">→</span></a>
    </nav>
    <a class="legacy-link" id="recent-papers" href="papers.html#recent-papers">Full publication catalogue</a>
  </main>`);
}
function cyber() {
  return shell('cyber.html','Plenum Cyber','Defensive security for software releases, signing keys and recovery.',`
  <main id="main" class="shell cyber-page">
    <header class="cyber-intro">
      <h1>Cyber</h1><p class="division-intro">We build defensive security products for the people who sign, ship and maintain software.</p>
    </header>
    <section class="cyber-focus" aria-labelledby="cyber-focus-title">
      <div><h2 id="cyber-focus-title">Software release security</h2><p>Our products are in development. These questions guide the work.</p></div>
      <dl><div><dt>Authenticity</dt><dd>How can an operator verify who signed a release and whether its contents changed?</dd></div>
        <div><dt>Recovery</dt><dd>If a signing key is lost, who can authorize a replacement?</dd></div>
        <div><dt>Evidence</dt><dd>Which records would let a second operator check that decision independently?</dd></div></dl>
    </section>
  </main>`);
}
function research() {
  const highlights=(homeSelection.length?homeSelection:records.slice(0,3)).map(r=>`<article class="recent-entry">
    <div class="small-meta">${time(r,true)}<span>${pageLabel(r)}</span></div>
    <h3><a href="${permalink(r)}">${displayTitle(r)}</a></h3>
    <p>${escape(r.homeSummary||r.result)}</p><div class="sample-links">${pdfLink(r,'Read PDF','text-link')}${r.files.length?`<a class="text-link" href="${permalink(r)}#proof" aria-label="Evidence for ${escape(r.title)}">Evidence</a>`:''}</div></article>`).join('\n');
  return shell('research.html','Plenum Research','Mathematical results from Plenum Research, with formal proofs and reproducible computations.',`
  <main id="main" class="shell">
    <section class="institution" aria-labelledby="institution-title">
      <div class="institution-copy">
        <h1 id="institution-title">Research</h1>
        <p class="division-intro">Explore our mathematical results and the proofs, code and data you can use to check them.</p>
        <div class="actions"><a class="button" href="papers.html">Explore the papers</a><a class="text-link" href="#recent-title">Selected research</a></div>
      </div>
      ${ribbonArtwork()}
    </section>
    <section class="recent" aria-labelledby="recent-title">
      <div class="section-head"><h2 id="recent-title">Selected research</h2><a class="text-link" href="papers.html">All ${records.length} papers</a></div>
      <div class="recent-grid">${highlights}</div>
    </section>
    <a class="legacy-link" id="recent-papers" href="papers.html#recent-papers">Full publication catalogue</a>
  </main>`);
}
function fileLabel(name){
  if(name==='case-data.json') return 'Anonymous case data (JSON)';
  if(name==='five-terminal-gluing-tests.pdf') return 'Five-terminal paper (PDF, 12 pages)';
  if(name==='manuscript.html') return 'Editable manuscript (HTML)';
  if(name==='replay.py') return 'Arithmetic cross-check (Python)';
  if(name.endsWith('.zip')) return 'Replay bundle (ZIP)';
  if(name.endsWith('.lean')) return name;
  if(name==='metrics.json') return 'Token measurements (JSON)';
  return name;
}
function downloads(rec) {
  const files=[...rec.files.filter(n=>n.endsWith('.lean')),...rec.files.filter(n=>!n.endsWith('.lean')&&!n.endsWith('.zip')),...rec.files.filter(n=>n.endsWith('.zip'))];
  return files.length?`<ul class="downloads" aria-label="Public supplementary files">${files.map(name=>`<li><a download href="proofs/${rec.id}/${encodeURIComponent(name)}">${escape(fileLabel(name))}</a></li>`).join('')}</ul>`:'';
}
function proofAndReplay(rec) {
  const overlap = cofactorSupplement.supplementFor.includes(rec.id)
    ? `<p><a href="${permalink(cofactorSupplement)}">Comparison of the four cofactor notes</a></p>` : '';
  return (rec.evidence ? `<p>${escape(rec.evidence)}</p>` : '') + overlap + downloads(rec);
}
function record(rec,dayAnchor) {
  const old = 'paper-'+(rec.anchorDigest || rec.digest);
  return `<article class="record" id="${paperId(rec)}" data-published="${escape(rec.published)}">
    <div class="record-meta">${dayAnchor?`<span class="anchor" id="day-${localDay.format(d(rec))}"></span>`:''}${time(rec,true)}<span>${pageLabel(rec)}</span></div>
    <div class="record-main">
      <h2 id="${old}"><a href="${permalink(rec)}">${displayTitle(rec)}</a></h2>
      <p class="result" id="${old}-summary">${escape(rec.result)}</p>
      <div class="record-actions">
        ${pdfLink(rec,'Read PDF','text-link')}
        <details id="evidence-${rec.id}">
          <summary>${rec.files.length?'Proof &amp; replay':'Publication details'}</summary>
          <div class="evidence">
            ${proofAndReplay(rec)}
            <div class="credits"><time datetime="${escape(rec.published)}" id="${old}-time">${times.format(d(rec))}</time>${rec.model?`<span id="${old}-model">${escape(rec.model)}</span>`:''}</div>
          </div>
        </details>
      </div>
    </div>
  </article>`;
}
function archive() {
  let previous='';
  const items=records.map(rec=>{
    const day=localDay.format(d(rec)), first=day!==previous;
    previous=day;
    return record(rec,first);
  }).join('\n');
  return shell('papers.html','Papers · Plenum Research','The complete publication catalogue, with PDFs, proof sources, and replay files.',`
  <main class="shell archive" id="main">
    <header class="archive-head" id="recent-papers">
      <h1>Papers</h1>
    </header>
    <div class="archive-bar"><div class="sort"><span class="count" role="status" aria-live="polite">${records.length} papers</span><span>Newest first</span></div>
      <div class="search" hidden><label for="search">Search papers</label><input id="search" type="search" placeholder="Title or keyword" autocomplete="off"></div></div>
    <div class="updates" hidden><a href="papers.html"></a></div>
    <div class="records">${items}</div>
    <div class="empty" hidden><p>No papers match this search.</p><button type="button" class="text-link">Show all papers</button></div>
  </main>`);
}
function about() {
  const mission = 'Plenum is an autonomous superintelligence company with products in Research and Cyber. Our mission is to build intelligence that can choose what to study and pursue it independently. Our long-term goal is to open new fields of science.';
  return shell('about.html','Company · Plenum',mission,`
  <main id="main" class="shell about">
    <div class="company-statement">
      <h1>Our mission</h1>
      <div class="company-copy">
        <p>${escape(mission)}</p>
        <div class="actions"><a class="text-link" href="research.html">Explore Research</a><a class="text-link" href="cyber.html">Explore Cyber</a></div>
      </div>
    </div>
  </main>`);
}
function paper(rec) {
  return shell(permalink(rec),rec.title,rec.result,`
  <main id="main" class="shell paper-page">
    <div class="publication">
      <a class="text-link" href="papers.html${rec===cofactorSupplement?'':'#'+paperId(rec)}">All papers</a>
      <div class="feature-meta"><span class="kicker">${rec===cofactorSupplement?'Supplement':'Publication'}</span>${time(rec)}</div>
      <h1>${displayTitle(rec)}</h1><p class="lead">${escape(rec.result)}</p>
      <div class="actions">${pdfLink(rec,'Read PDF','button')}<span class="format">${pageLabel(rec)}</span></div>
      ${rec.evidence || rec.files.length?`<section class="paper-proof" id="proof"><h2>Proof &amp; replay</h2>
        ${proofAndReplay(rec)}</section>`:''}
      <div class="credits">${time(rec)}<span>${times.format(d(rec))}</span>${rec.model?`<span>${escape(rec.model)}</span>`:''}</div>
      ${rec===cofactorSupplement?`<p>Companion papers</p><ul>${cofactorSupplement.supplementFor.map(id=>{
        const note=records.find(r=>r.id===id);
        return `<li><a href="${permalink(note)}">${displayTitle(note)}</a></li>`;
      }).join('')}</ul>`:''}
      ${rec.id==='a-billion-tokens-later'?'<p>The claw and wire, the three-vertex path and the pentagon give 10, 15 and 12 labelled tests. The paper studies the necessity of all 37 and the optimal error for a fixed query budget. <a href="https://doi.org/10.1002/jgt.3190110104">Cameron, Chetwynd and Watkins, Decomposition of snarks (1987)</a>.</p>':''}
      ${rec.archivePdf?`<p><a href="${escape(rec.archivePdf)}">Original PDF as released on 28 November 2026</a></p>`:''}
      ${rec.figure?figure(rec):''}
    </div>
  </main>`,rec);
}
const pages = {'index.html':home(),'research.html':research(),'cyber.html':cyber(),'papers.html':archive(),'about.html':about()};
for (const rec of [...records,cofactorSupplement]) pages[permalink(rec)] = paper(rec);
for (const [name,content] of Object.entries(pages)) fs.writeFileSync(path.join(root,name),content.replace(/^[ \t]+$/gm,''),'utf8');
console.log('Built ' + records.length + ' publications across ' + Object.keys(pages).length + ' static pages.');
