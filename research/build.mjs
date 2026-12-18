import fs from 'node:fs';
import { arrow, gallery } from './edition.mjs';
import { navigationHead } from '../navigation-head.mjs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { researchCatalogue } from './publication-feed.mjs';
import { forms, artwork, detail } from './forms.mjs';
import { strategyPage } from './p-vs-np.mjs';
import { masthead } from '../masthead.mjs';
import { renderFinding } from './finding-plates.mjs';

const root = path.dirname(fileURLToPath(import.meta.url));
const siteURL = 'https://officialhelsing.github.io/Plenum/research/';
const records = JSON.parse(fs.readFileSync(path.join(root, 'catalogue.json'), 'utf8'));
const findings = JSON.parse(fs.readFileSync(path.join(root, 'findings.json'), 'utf8'));
const cofactorSupplement = JSON.parse(fs.readFileSync(path.join(root,'cofactor-supplement.json'),'utf8'));
const ids = new Set();
const pdfs = new Set();
const publicFields = new Set(['id','title','published','pdf','pages','model','result','evidence','files','homeSummary','figure','anchorDigest','archivePdf','supplementFor','disproves']);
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
  if (rec.figure) {
    checkPath(rec.figure.image, /^[A-Za-z0-9_-]+\.(?:png|webp|jpg)$/);
    if (!rec.figure.alt || !rec.figure.caption || !Number.isInteger(rec.figure.sourcePage) || rec.figure.sourcePage < 1 || rec.figure.sourcePage > rec.pages) throw new Error('Invalid publication figure: ' + rec.id);
  }
  if (!rec.title?.trim() || !rec.result?.trim() || !Number.isInteger(rec.pages) || rec.pages < 1 ||
      !/T.*(?:Z|[+-]\d{2}:\d{2})$/.test(rec.published) || !Number.isFinite(Date.parse(rec.published))) throw new Error('Incomplete publication: ' + rec.id);
  if (!Array.isArray(rec.files) || (rec.files.length && !rec.evidence?.trim())) throw new Error('Incomplete evidence: ' + rec.id);
  if (rec.model != null && rec.model !== 'GPT-6.2 · Extra High') throw new Error('Unapproved public model label: ' + rec.id);
  if (/\bLean\b/i.test(rec.evidence || '') && !rec.files.some(name => name.endsWith('.lean'))) throw new Error('Missing direct Lean source: ' + rec.id);
  if (rec.anchorDigest && !/^[0-9a-f]{64}$/.test(rec.anchorDigest)) throw new Error('Invalid bookmark digest: ' + rec.id);
  for (const name of rec.files) {
    if (!/^[A-Za-z0-9][A-Za-z0-9._-]*$/.test(name)) throw new Error('Invalid supplement name');
    checkPath('proofs/' + rec.id + '/' + name, /^proofs\/[^/]+\/[^/]+$/);
  }
  rec.digest = createHash('sha256').update(fs.readFileSync(path.join(root, rec.pdf))).digest('hex');
}
if (!records.length) throw new Error('At least one paper is required.');
const answers = new Map();
for (const rec of records.filter(r => r.disproves)) {
  const question = records.find(r => r.id === rec.disproves);
  if (!question || question === rec || answers.has(question)) throw new Error('Invalid question link for ' + rec.id);
  answers.set(question, rec);
}
function resultText(rec) {
  const answer = answers.get(rec);
  const related = answer || (rec.disproves && records.find(r => r.id === rec.disproves));
  const label = answer ? 'Read the disproof' : 'Read the original conjecture';
  return escape(rec.result) + (related ? ` <a href="${permalink(related)}">${label}</a>` : '');
}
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
const latest = records[0];
const journalStyles = { 'index.html': 'thumbs-2', 'papers.html': 'paper-search-2' };
const frontierArtwork = '<img src="frontier-portrait.png" width="960" height="960" alt="A halftone portrait of Jesus surrounded by code and prismatic light">';
function shell(route,title,description,main,publication=null) {
  const preview = ['plenum-preview-v1.jpg?v=inquiry', 'Fine black paths spreading from a common point on a white field.'];
  return `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  ${navigationHead('../')}
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="color-scheme" content="dark">
  <meta name="theme-color" content="#000000">
  <style>
    :where(html) { color-scheme: dark; background: #000; }
  </style>
  <script>
    const root = document.documentElement;
    root.classList.add('js');
    const entry = performance.getEntriesByType('navigation')[0];
${route==='index.html' ? `    // Choose once before the browser can download a different fallback.
    const ids = ${JSON.stringify(forms.map(f=>f.id))};
    const target = new URLSearchParams(location.search).get('shape');
    const first = ids.includes(target) ? target : ids[Math.floor(Math.random()*ids.length)];
    root.dataset.initialForm = first;
    const poster = document.createElement('link');
    poster.rel = 'preload';
    poster.as = 'image';
    poster.href = 'forms/' + first + '-dark.webp';
    document.head.append(poster);
` : ''}    const internal = document.referrer && new URL(document.referrer).origin === location.origin;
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
  <meta property="og:site_name" content="Plenum Research">
  <meta property="og:title" content="${escape(title)}">
  <meta property="og:description" content="${escape(description)}">
  <meta property="og:url" content="${siteURL}${route==='index.html'?'':route}">
  <meta property="og:image" content="${siteURL}${preview[0]}">
  <meta property="og:image:type" content="image/jpeg">
  <meta property="og:image:width" content="1200">
  <meta property="og:image:height" content="630">
  <meta property="og:image:alt" content="${preview[1]}">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:image" content="${siteURL}${preview[0]}">
  <meta name="twitter:image:alt" content="${preview[1]}">
  <link rel="alternate" type="application/json" title="Research catalogue" href="entries.json">
  <link rel="icon" href="plenum-icon.png?v=knot-1" type="image/png" sizes="180x180">
  <link rel="icon" href="plenum-mark.svg?v=knot-1" type="image/svg+xml" sizes="any">
  <link rel="apple-touch-icon" href="plenum-icon.png?v=knot-1" sizes="180x180">
  <link rel="stylesheet" href="journal.css?v=${journalStyles[route] ?? 'nav-1'}-weave1">
  <link rel="stylesheet" href="../masthead.css?v=clear-2">${route === 'p-vs-np.html' || route === 'index.html' ? '\n  <link rel="stylesheet" href="p-vs-np.css?v=' + (route === 'p-vs-np.html' ? 'sections-1' : 'tree-2-atlas') + '">' : ''}
${route === 'index.html' || forms.some(f=>route===f.id+'.html') ? '  <link rel="stylesheet" href="forms.css?v=direct-1"><script type="module" src="form-view.js?v=gallery-2"></script>\n' : ''}  <link rel="stylesheet" href="../atlas.css?v=caret-1">
  <link rel="stylesheet" href="edition.css${route === 'p-vs-np.html' ? '?v=sections-1' : ''}">
  <script defer src="../scroll.js"></script>
  ${route === 'index.html' || route === 'p-vs-np.html' ? '<link rel="stylesheet" href="../fleet-intro.css?v=' + (route === 'index.html' ? 'credit-4' : 'terminal-3') + '"><script defer src="../fleet-intro.js?v=terminal-3"></script>\n  ' : ''}<script defer src="journal.js?v=atlas-${route === 'papers.html' ? 'paper-order-2' : route === 'index.html' ? 'thumbs-1' : 'research-1'}"></script>
</head>
<body data-route="${route}" data-newest="${escape(latest.published)}">
  ${masthead('research/' + route)}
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
function research() {
  if (new Set(findings.map(f => f.paper)).size !== findings.length) throw new Error('Duplicate illustrated finding');
  const illustrated = findings.map(({paper, title, summary, alt}) => {
    const rec = records.find(record => record.id === paper);
    if (!rec || !title || !summary || !alt) throw new Error('Incomplete illustrated finding: ' + paper);
    const plate = renderFinding(rec.id, escape(title));
    const image = 'findings/' + rec.id + (plate ? '.svg' : '.webp');
    if (!/^findings\/[a-z0-9-]+\.(?:svg|webp)$/.test(image)) throw Error('Invalid finding ID');
    if (plate) fs.writeFileSync(path.join(root,image),plate);
    checkPath(image, /^findings\/[a-z0-9-]+\.(?:svg|webp)$/);
    // Never use a preview made from an earlier diagram. The original SVG is
    // still the print and fallback source, even without the optional WebPs.
    const digest = plate && createHash('sha256').update(plate).digest('hex').slice(0,12);
    const preview = 'findings/' + rec.id + '-' + digest;
    const cached = plate && ['dark', 'light'].every(theme =>
      fs.existsSync(path.join(root, preview + '-' + theme + '.webp')));
    const img = `<img id="diagram-${rec.id}" src="${image}?v=3" alt="${escape(alt)}" width="${plate?520:1040}" height="${plate?308:600}" loading="lazy" decoding="async">`;
    return `<article class="finding">
      <a class="finding-link" href="${permalink(rec)}" aria-labelledby="finding-${rec.id}" aria-describedby="diagram-${rec.id}">
        ${cached ? `<picture><source type="image/webp" media="screen" data-plate="${preview}" srcset="${preview}-dark.webp">${img}</picture>` : img}
        <h3 id="finding-${rec.id}">${escape(title)}<span aria-hidden="true">→</span></h3>
      </a>
      <p>${escape(summary)}</p>
    </article>`;
  }).join('\n');
  const highlights=(homeSelection.length?homeSelection:records.slice(0,3)).map(r=>`<article class="recent-entry">
    <div class="small-meta">${time(r,true)}<span>${pageLabel(r)}</span></div>
    <h3><a href="${permalink(r)}">${displayTitle(r)}</a></h3>
    <p>${escape(r.homeSummary||r.result)}</p><div class="sample-links">${pdfLink(r,'Read PDF','text-link')}${r.files.length?`<a class="text-link" href="${permalink(r)}#proof" aria-label="Evidence for ${escape(r.title)}">Evidence</a>`:''}</div></article>`).join('\n');
  return shell('index.html','Plenum Research','An Autonomous SI Company focused on deep research. Explore our mathematical results, proofs and reproducible computations.',`
  <main id="main" class="shell">
    <section class="institution" aria-labelledby="institution-title">
      <div class="institution-copy">
        <h1 id="institution-title">Mathematical<br>instinct</h1>
        <p class="company-intro">A machine can check a proof. How does it choose which conjecture to pursue?</p>
        <div class="actions"><a class="button" href="papers.html">Read the papers ${arrow}</a><span class="format">Powered by <a href="../lab/" aria-label="ALCHMY, Plenum Lab"><svg viewBox="0 0 35 7" width="65" height="13" aria-hidden="true" style="vertical-align:-1px" shape-rendering="crispEdges" focusable="false"><path fill="currentColor" d="M1 0h1v1h-1zM2 0h1v1h-1zM3 0h1v1h-1zM0 1h1v1h-1zM4 1h1v1h-1zM0 2h1v1h-1zM4 2h1v1h-1zM0 3h1v1h-1zM1 3h1v1h-1zM2 3h1v1h-1zM3 3h1v1h-1zM4 3h1v1h-1zM0 4h1v1h-1zM4 4h1v1h-1zM0 5h1v1h-1zM4 5h1v1h-1zM0 6h1v1h-1zM4 6h1v1h-1zM6 0h1v1h-1zM6 1h1v1h-1zM6 2h1v1h-1zM6 3h1v1h-1zM6 4h1v1h-1zM6 5h1v1h-1zM6 6h1v1h-1zM7 6h1v1h-1zM8 6h1v1h-1zM9 6h1v1h-1zM10 6h1v1h-1zM13 0h1v1h-1zM14 0h1v1h-1zM15 0h1v1h-1zM12 1h1v1h-1zM16 1h1v1h-1zM12 2h1v1h-1zM12 3h1v1h-1zM12 4h1v1h-1zM12 5h1v1h-1zM16 5h1v1h-1zM13 6h1v1h-1zM14 6h1v1h-1zM15 6h1v1h-1zM18 0h1v1h-1zM22 0h1v1h-1zM18 1h1v1h-1zM22 1h1v1h-1zM18 2h1v1h-1zM22 2h1v1h-1zM18 3h1v1h-1zM19 3h1v1h-1zM20 3h1v1h-1zM21 3h1v1h-1zM22 3h1v1h-1zM18 4h1v1h-1zM22 4h1v1h-1zM18 5h1v1h-1zM22 5h1v1h-1zM18 6h1v1h-1zM22 6h1v1h-1zM24 0h1v1h-1zM28 0h1v1h-1zM24 1h1v1h-1zM25 1h1v1h-1zM27 1h1v1h-1zM28 1h1v1h-1zM24 2h1v1h-1zM26 2h1v1h-1zM28 2h1v1h-1zM24 3h1v1h-1zM26 3h1v1h-1zM28 3h1v1h-1zM24 4h1v1h-1zM28 4h1v1h-1zM24 5h1v1h-1zM28 5h1v1h-1zM24 6h1v1h-1zM28 6h1v1h-1zM30 0h1v1h-1zM34 0h1v1h-1zM30 1h1v1h-1zM34 1h1v1h-1zM31 2h1v1h-1zM33 2h1v1h-1zM32 3h1v1h-1zM32 4h1v1h-1zM32 5h1v1h-1zM32 6h1v1h-1z"/></svg></a></span></div>
      </div>
      ${artwork(forms[0], true)}
    </section>
    <a class="problem-link" href="p-vs-np.html"><span>P <i>vs</i> NP</span><span>Our approach to the <span class="problem-long">Millennium Prize Problem</span><span class="problem-short">problem</span></span><span aria-hidden="true">→</span></a>
    <section class="recent" aria-labelledby="recent-title">
      <div class="section-head"><h2 id="recent-title">Selected research</h2><a class="text-link" href="papers.html">All ${records.length} papers</a></div>
      <div class="recent-grid">${highlights}</div>
    </section>
    <section class="findings" id="findings" aria-labelledby="findings-title">
      <div class="section-head"><h2 id="findings-title">Findings in brief</h2></div>
      <div class="finding-grid">${illustrated}</div>
    </section>
    <a class="legacy-link" id="recent-papers" href="papers.html#recent-papers">Full publication catalogue</a>
  </main>
  <template id="frontier-art"><dialog class="frontier-view" aria-label="Frontier artwork" autofocus>${frontierArtwork}</dialog></template>
  <script defer src="frontier.js?v=glitch-2"></script>`);
}
function fileLabel(name, paperId){
  if(paperId==='projective-simplex' && name==='proof.zip') return 'Complete supplement (ZIP)';
  if(name==='ProjectiveSimplex-Lean.zip') return 'Full Lean project and replay instructions (ZIP)';
  if(name==='journal.html') return 'Editable manuscript (HTML)';
  if(name==='case-data.json') return 'Anonymous case data (JSON)';
  if(name==='five-terminal-gluing-tests.pdf') return 'Five-terminal paper (PDF, 10 pages)';
  if(name==='manuscript.html') return 'Editable manuscript (HTML)';
  if(name==='replay.py') return 'Arithmetic cross-check (Python)';
  if(name.endsWith('.zip')) return 'Replay bundle (ZIP)';
  if(name.endsWith('.lean')) return name;
  if(name==='metrics.json') return 'Token measurements (JSON)';
  return name;
}
function downloads(rec) {
  const files=[...rec.files.filter(n=>n.endsWith('.lean')),...rec.files.filter(n=>!n.endsWith('.lean')&&!n.endsWith('.zip')),...rec.files.filter(n=>n.endsWith('.zip'))];
  const lean = files.filter(name => name.endsWith('.lean'));
  if (lean.length > 10 && files.includes('proof.zip')) {
    return fileList(rec, files.filter(name => !name.endsWith('.lean'))) +
      `<details><summary>Individual Lean files (${lean.length})</summary>${fileList(rec, lean)}</details>`;
  }
  return fileList(rec, files);
}
function fileList(rec, files) {
  return files.length?`<ul class="downloads" aria-label="Public supplementary files">${files.map(name=>`<li><a download href="proofs/${rec.id}/${encodeURIComponent(name)}">${escape(fileLabel(name, rec.id))}</a></li>`).join('')}</ul>`:'';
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
      <p class="result" id="${old}-summary">${resultText(rec)}</p>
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
      <div><h1>Papers</h1></div>
      <div class="search" hidden><label for="search"><svg width="22" height="22" viewBox="0 0 24 24" stroke="currentColor" stroke-width="1.5" fill="none" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15 15l6 6"/></svg><span>Search papers</span></label><input id="search" type="search" placeholder="Search papers and proofs" autocomplete="off"></div>
    </header>
    <div class="archive-bar"><div class="sort"><span class="count" role="status" aria-live="polite">${records.length} papers</span>
      <div class="paper-order" role="group" aria-label="Sort papers by publication date" hidden>
        <button type="button" value="newest" aria-pressed="true">Newest</button>
        <button type="button" value="oldest" aria-pressed="false">Oldest</button>
      </div><noscript><span>Newest first</span></noscript></div>
      <div class="paper-density" role="group" aria-label="Paper list layout" hidden>
        <button type="button" value="abstracts" aria-pressed="true">Summaries</button>
        <button type="button" value="index" aria-pressed="false">Titles</button>
      </div></div>
    <div class="updates" hidden><a href="papers.html"></a></div>
    <div class="records">${items}</div>
    <div class="empty" hidden><p>No papers match this search.</p><button type="button" class="text-link">Show all papers</button></div>
  </main>`);
}
function about() {
  const mission = 'Plenum Research is an Autonomous Super Intelligence Company (ASIC). Our mission is to build intelligence that can choose what to study and pursue it independently. Our long-term goal is to open new fields of science.';
  return shell('about.html','Company · Plenum Research',mission,`
  <main id="main" class="shell about">
    <div class="company-statement">
      <div><h1>Our mission</h1></div>
      <div class="company-copy">
        <p>${escape(mission)}</p>
        <a href="papers.html" class="atlas-link">Explore the papers ${arrow}</a>
      </div>
      <figure class="mission-weave" role="img" aria-label="A moving projection of a woven three-four torus knot"><canvas aria-hidden="true"></canvas></figure>
    </div>
  </main>
  <script type="module" src="weave.js"></script>`);
}
function moved(destination, label) {
  const canonical = new URL(destination, siteURL).href;
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${escape(label)}</title><link rel="canonical" href="${escape(canonical)}">
  <script>const next = new URL(${JSON.stringify(destination)}, location.href); next.search = location.search; next.hash = location.hash; location.replace(next.href);</script>
  <noscript><meta http-equiv="refresh" content="0;url=${escape(destination)}"></noscript></head>
  <body><p><a href="${escape(destination)}">Continue to ${escape(label)}</a></p></body></html>\n`;
}
function paper(rec) {
  return shell(permalink(rec),rec.title,rec.result,`
  <main id="main" class="shell paper-page">
    <div class="publication">
      <aside class="reading-rail" aria-label="Paper navigation">
      <a class="text-link" href="papers.html${rec===cofactorSupplement?'':'#'+paperId(rec)}">${arrow} All papers</a>
        <div class="actions">${pdfLink(rec,'Read PDF','button')}</div>
        ${rec.evidence || rec.files.length?'<a class="jump-proof" href="#proof">Proof &amp; replay <span aria-hidden="true">↓</span></a>':''}
        <details class="cite"><summary>Cite this paper</summary><p>${escape(rec.title)}. <i>Plenum Research</i>, ${time(rec)}. <span class="cite-address">${siteURL}${permalink(rec)}</span></p><button type="button" class="text-link copy-cite" aria-live="polite" hidden>Copy citation</button></details>
      </aside>
      <article class="reader">
      <div class="feature-meta">${rec===cofactorSupplement?'<span class="kicker">Supplement</span>':''}${time(rec)}<span class="page-count">${pageLabel(rec)}</span></div>
      <h1>${displayTitle(rec)}</h1><p class="lead">${resultText(rec)}</p>
      ${rec.evidence || rec.files.length?`<section class="paper-proof" id="proof"><h2>Proof &amp; replay</h2>
        ${proofAndReplay(rec)}</section>`:''}
      <div class="credits">${time(rec)}<span>${times.format(d(rec))}</span>${rec.model?`<span>${escape(rec.model)}</span>`:''}</div>
      ${rec===cofactorSupplement?`<p>Companion papers</p><ul>${cofactorSupplement.supplementFor.map(id=>{
        const note=records.find(r=>r.id===id);
        return `<li><a href="${permalink(note)}">${displayTitle(note)}</a></li>`;
      }).join('')}</ul>`:''}
      ${rec.id==='a-billion-tokens-later'?'<p>The claw and wire, the three-vertex path and the pentagon give 10, 15 and 12 labelled tests. The paper studies the necessity of all 37 and the optimal error for a fixed query budget. <a href="https://doi.org/10.1002/jgt.3190110104">Cameron, Chetwynd and Watkins, Decomposition of snarks (1987)</a>.</p>':''}
      ${rec.figure?figure(rec):''}
      </article>
    </div>
  </main>`,rec);
}
function artifact(relative, role) {
  const data = fs.readFileSync(path.join(root, relative));
  return { url: relative, role, bytes: data.length, sha256: createHash('sha256').update(data).digest('hex') };
}
const catalogue = researchCatalogue(records, cofactorSupplement, artifact);
fs.writeFileSync(path.join(root, 'entries.json'), JSON.stringify(catalogue, null, 2) + '\n');
const pages = {
  ...Object.fromEntries(forms.map(f=>[f.id+'.html',shell(f.id+'.html',f.name+' · Plenum Research',f.description,detail(f))])),
  'p-vs-np.html': shell('p-vs-np.html', 'P vs NP · Plenum Research', 'Why Plenum is studying the cost of recognizing small circuits, and what remains to prove P ≠ NP.', strategyPage()),
  'gallery.html': shell('gallery.html', 'Mathematical forms · Plenum Research', 'Explore mathematical forms and their geometry.', gallery(forms)),
  'index.html': research(), 'papers.html': archive(), 'filters.html': moved('paper-minimal-prime-filters.html', 'Minimal prime filters at 76,441'),
  'research.html': moved('./', 'Plenum Research'), 'about.html': moved('./', 'Plenum Research'),
  'frontier.html': `<!doctype html><html lang="en"><head><meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1"><title>Frontier · Plenum Research</title>
  <script>location.replace('./#frontier');</script>
  <noscript><meta http-equiv="refresh" content="3;url=./"></noscript>
  <style>body{margin:0;background:#000;caret-color:transparent}img{display:block;width:100%;height:100vh;height:100dvh;object-fit:contain}
  @media (max-width:48rem),(hover:none) and (pointer:coarse){img{object-fit:cover}}</style>
  </head><body><a href="../lab/" aria-label="Return to Plenum Lab">${frontierArtwork}</a></body></html>\n`,
  'technology.html': moved('papers.html', 'Plenum Research papers')
};
for (const rec of [...records,cofactorSupplement]) pages[permalink(rec)] = paper(rec);
const publicIds = new Set();
for (const entry of catalogue.entries) {
  if (publicIds.has(entry.id)) throw new Error('Duplicate publication ID: ' + entry.id);
  publicIds.add(entry.id);
  const [file, anchor] = entry.url.split('#');
  if (!pages[file] || (anchor && !pages[file].includes('id="' + anchor + '"'))) {
    throw new Error('Missing publication destination: ' + entry.url);
  }
}
for (const [name,content] of Object.entries(pages)) fs.writeFileSync(path.join(root,name),content.replace(/^[ \t]+$/gm,''),'utf8');
console.log('Built ' + records.length + ' publications across ' + Object.keys(pages).length + ' static pages.');
