import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { collections } from './collections.mjs';
import { ribbonArtwork } from './method.mjs';

const root = path.dirname(fileURLToPath(import.meta.url));
const siteURL = 'https://officialhelsing.github.io/PlenumResearch/';
const records = JSON.parse(fs.readFileSync(path.join(root, 'catalogue.json'), 'utf8'));
const ids = new Set();
const pdfs = new Set();
const publicFields = new Set(['id','title','published','pdf','pages','model','result','evidence','files','homeSummary','figure','anchorDigest','archivePdf']);
function escape(value) {
  return String(value).replace(/[&<>"']/g, c => ({'&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;'}[c]));
}
function checkPath(relative, pattern) {
  if (!pattern.test(relative) || !fs.statSync(path.join(root, relative)).isFile()) throw new Error('Missing or invalid publication file: ' + relative);
}
for (const rec of records) {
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

const byId = new Map(records.map(r => [r.id,r]));
const parent = new Map();
const grouped = new Map();
for (const group of collections) {
  if (!byId.has(group.lead) || grouped.has(group.lead)) throw new Error('Invalid collection lead');
  grouped.set(group.lead,group);
  for (const id of group.related) {
    if (!byId.has(id) || parent.has(id) || id===group.lead) throw new Error('Invalid related edition: '+id);
    parent.set(id,group.lead);
  }
}
if ([...grouped.keys()].some(id=>parent.has(id))) throw new Error('Nested collections');
const shelf = records.filter(r=>!parent.has(r.id));
const dates = new Intl.DateTimeFormat('en-GB',{timeZone:'America/New_York',day:'numeric',month:'long',year:'numeric'});
const shortDates = new Intl.DateTimeFormat('en-GB',{timeZone:'America/New_York',day:'numeric',month:'short',year:'numeric'});
const times = new Intl.DateTimeFormat('en-US',{timeZone:'America/New_York',hour:'numeric',minute:'2-digit',second:'2-digit',timeZoneName:'short'});
const localDay = new Intl.DateTimeFormat('sv-SE',{timeZone:'America/New_York',year:'numeric',month:'2-digit',day:'2-digit'});
const d = rec => new Date(rec.published);
const time = (rec, short=false) => `<time datetime="${escape(rec.published)}">${(short?shortDates:dates).format(d(rec))}</time>`;
const paperId = rec => 'paper-' + rec.id;
const permalink = rec => paperId(rec) + '.html';
const displayTitle = rec => escape(rec.title).replaceAll('Erdős-Straus','<span class="equation-name">Erdős-Straus</span>');
const nav = (route, file, label) => `<a href="${file}"${route===file?' aria-current="page"':''}>${label}</a>`;
const latest = records[0];
function shell(route,title,description,main,publication=null) {
  return `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="color-scheme" content="dark">
  <meta name="theme-color" content="#141516">
  <style>
    :where(html) { color-scheme: dark; background: #141516; }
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
  <meta property="og:site_name" content="Plenum Research">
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
  <link rel="icon" href="plenum-icon.png?v=offset-pr" type="image/png">
  <link rel="apple-touch-icon" href="plenum-icon.png?v=offset-pr" sizes="180x180">
  <link rel="stylesheet" href="journal.css?v=arrival-1">
  <script defer src="journal.js?v=arrival-1"></script>
</head>
<body data-route="${route}" data-newest="${escape(latest.published)}">
  <a class="skip" href="#main">Skip to content</a>
  <header class="mast shell"><a class="brand" href="index.html" aria-label="Plenum Research home"><img src="plenum-lockup.svg" width="196" height="68" alt="Plenum Research"></a>
    <nav aria-label="Main navigation">${nav(route,'papers.html','Papers')}${nav(route,'about.html','Company')}
      <button type="button" class="theme-toggle" aria-label="Dark mode" aria-pressed="true" hidden>
        <svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true" focusable="false">
          <path class="moon" d="M20 14.2A8.4 8.4 0 0 1 9.8 4a8.3 8.3 0 1 0 10.2 10.2Z"/>
          <g class="sun"><circle cx="12" cy="12" r="3.8"/><path d="M12 2.2v2.1m0 15.4v2.1M2.2 12h2.1m15.4 0h2.1M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/></g>
        </svg>
      </button>
    </nav>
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
  const highlights=(homeSelection.length?homeSelection:records.slice(0,3)).map(r=>`<article class="recent-entry">
    <div class="small-meta">${time(r,true)}<span>${pageLabel(r)}</span></div>
    <h3><a href="${permalink(r)}">${displayTitle(r)}</a></h3>
    <p>${escape(r.homeSummary||r.result)}</p><div class="sample-links">${pdfLink(r,'Read PDF','text-link')}${r.files.length?`<a class="text-link" href="${permalink(r)}#proof" aria-label="Evidence for ${escape(r.title)}">Evidence</a>`:''}</div></article>`).join('\n');
  return shell('index.html','Plenum Research','An Autonomous Super Intelligence Company (ASIC) for deep research. Read our AI-assisted mathematics papers and check their proofs.',`
  <main id="main" class="shell">
    <section class="institution" aria-labelledby="institution-title">
      <div class="institution-copy">
        <h1 id="institution-title">An Autonomous <span class="company-term">Super Intelligence</span> Company (ASIC) for <em>deep research</em>.</h1>
        <div class="actions"><a class="button" href="papers.html">Explore the papers</a><a class="text-link" href="about.html">About Plenum</a></div>
      </div>
      ${ribbonArtwork()}
    </section>
    <section class="recent" aria-labelledby="recent-title">
      <div class="section-head"><h2 id="recent-title">Selected research</h2><a class="text-link" href="papers.html">Browse the catalogue</a></div>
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
  return (rec.evidence ? `<p>${escape(rec.evidence)}</p>` : '') + downloads(rec);
}
function relatedEditions(rec, archive=false) {
  const group=grouped.get(rec.id);
  if (!group) return '';
  return `<div class="related-editions"><p><strong>${escape(group.label)}</strong></p><ul>${group.related.map(id=>{
    const item=byId.get(id);
    const bookmark='paper-'+(item.anchorDigest||item.digest);
    const aliases=archive?[bookmark,bookmark+'-summary',bookmark+'-time',bookmark+'-model','evidence-'+item.id].map(key=>'<span id="'+key+'"></span>').join(''):'';
    return `<li${archive?' id="'+paperId(item)+'"':''}>${aliases}<a href="${permalink(item)}">${displayTitle(item)}</a></li>`;
  }).join('')}</ul></div>`;
}
function record(rec,dayAnchor) {
  const old = 'paper-'+(rec.anchorDigest || rec.digest);
  return `<article class="record" id="${paperId(rec)}" data-published="${escape(rec.published)}">
    <div class="record-meta">${dayAnchor?`<span class="anchor" id="day-${localDay.format(d(rec))}"></span>`:''}${time(rec,true)}<span>${pageLabel(rec)}</span></div>
    <div class="record-main">
      <h2 id="${old}"><a href="${permalink(rec)}">${displayTitle(rec)}</a></h2>
      <p class="result" id="${old}-summary">${escape(rec.result)}</p>${relatedEditions(rec,true)}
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
  const items=shelf.map(rec=>{
    const day=localDay.format(d(rec)), first=day!==previous;
    previous=day;
    return record(rec,first);
  }).join('\n');
  return shell('papers.html','Papers · Plenum Research','The complete publication catalogue, with PDFs, proof sources, and replay files.',`
  <main class="shell archive" id="main">
    <header class="archive-head" id="recent-papers">
      <h1>Papers</h1>
      <p class="archive-intro">Related editions share one entry. Earlier papers and their proof downloads remain accessible under each study. <a href="corrections.html">Corrections and edition history</a>.</p>
    </header>
    <div class="archive-bar"><div class="sort"><span class="count" role="status" aria-live="polite">${shelf.length} entries</span><span>Newest first</span></div>
      <div class="search" hidden><label for="search">Search papers</label><input id="search" type="search" placeholder="Title or keyword" autocomplete="off"></div></div>
    <div class="updates" hidden><a href="papers.html"></a></div>
    <div class="records">${items}</div>
    <div class="empty" hidden><p>No papers match this search.</p><button type="button" class="text-link">Show all papers</button></div>
  </main>`);
}
function about() {
  const mission = 'Plenum Research is an Autonomous Super Intelligence Company (ASIC). We are building research systems that can choose a scientific question and pursue it independently.';
  return shell('about.html','Company · Plenum Research',mission,`
  <main id="main" class="shell about">
    <div class="company-statement">
      <h1>What we’re building</h1>
      <div class="company-copy">
        <p>${escape(mission)}</p>
        <p>Our first publications are AI-assisted mathematics with checkable proofs. Founder Ryan S. Baker chose the questions, directed the investigations and required replayable evidence. The AI systems credited in the papers developed the mathematics, ran the computations and drafted the manuscripts.</p>
        <p>Each paper states what its proofs and calculations cover. For example, the tree paper proves exact formulas for paths and double stars. Its bound for general trees remains a conjecture.</p>
        <a class="text-link explore" href="papers.html">Explore the papers</a>
      </div>
    </div>
  </main>`);
}
function paper(rec) {
  return shell(permalink(rec),rec.title,rec.result,`
  <main id="main" class="shell paper-page">
    <div class="publication">
      <a class="text-link" href="papers.html#${paperId(rec)}">All papers</a>
      <div class="feature-meta"><span class="kicker">Publication</span>${time(rec)}</div>
      ${parent.has(rec.id)?`<p><a href="${permalink(byId.get(parent.get(rec.id)))}">Read the ${parent.get(rec.id)==='fixed-cofactor-study'?'consolidated study':'related study'}</a></p>`: ''}<h1>${displayTitle(rec)}</h1><p class="lead">${escape(rec.result)}</p>
      <div class="actions">${pdfLink(rec,'Read PDF','button')}<span class="format">${pageLabel(rec)}</span></div>
      ${rec.evidence || rec.files.length?`<section class="paper-proof" id="proof"><h2>Proof &amp; replay</h2>
        ${proofAndReplay(rec)}</section>`:''}
      <div class="credits">${time(rec)}<span>${times.format(d(rec))}</span>${rec.model?`<span>${escape(rec.model)}</span>`:''}</div>
      ${relatedEditions(rec)}
      ${rec.id==='root-orbit-precision'?'<p>Prior work by Aliste-Prieto, de Mier and Zamora proves that the full rooted U-polynomial distinguishes rooted trees. This paper asks how many low-weight coefficients are sufficient to recover attachment-site multiplicities. <a href="https://arxiv.org/abs/2002.08186">Read the prior paper</a>.</p>':''}
      ${rec.id==='a-billion-tokens-later'?'<p>The wire and claw, the three-vertex path and the pentagon are classical five-terminal completions. Their labelled forms supply 10, 15 and 12 tests. Plenum’s paper treats the necessity of all 37 and the optimal error with a fixed query budget. <a href="https://doi.org/10.1002/jgt.3190110104">Cameron, Chetwynd and Watkins (1987)</a>.</p>':''}
      ${rec.archivePdf?`<p><a href="${escape(rec.archivePdf)}">Original PDF as released on 28 November 2026</a></p>`:''}
      ${rec.figure?figure(rec):''}
    </div>
  </main>`,rec);
}
function corrections() {
  return shell('corrections.html','Corrections and editions · Plenum Research','Catalogue consolidation and source-file corrections made on 29 November 2026.',`
  <main id="main" class="shell paper-page"><div class="publication">
    <p><a href="papers.html">Research catalogue</a></p><h1>Corrections and edition history</h1>
    <p>29 November 2026</p>
    <h2>Four notes collected into one paper</h2>
    <p>The <a href="paper-fixed-cofactor-study.html">fixed-cofactor study</a> presents the prime-power least modulus, residue counts, Mersenne witness multiplicities and unordered expansion counts together. Its four predecessors remain available on their original paper pages. The 76,441 filter paper is grouped with the table it uses. The two papers on large cofactors share an entry and specify their different input families.</p>
    <h2>Manuscript files and proof coverage</h2>
    <p>The earlier ZIPs for the exact upper band, largest shifted cofactors, least moduli, Mersenne shifted cofactors, pentagon gluings and the prime cofactor at 76,441 omitted editable manuscripts promised in the PDFs. The reader editions embed the corrected ZIPs. The same files can be downloaded from their paper pages.</p>
    <p>In <a href="paper-a-billion-tokens-later.html">the retrospective</a>, the four supporting graph notes for §§8–11 of Paper III are in the replay ZIP. The case data contain anonymous review and adoption statuses and aggregate event counts. Individual evidence locations are unavailable. The five-terminal classification, minimax bound and small-cut reduction use written arguments and finite checks. The Lean files establish supporting lemmas.</p>
    <h2>Attribution and scope</h2>
    <p>Cameron, Chetwynd and Watkins’s five-edge-cut work precedes the three completion shapes used by the 37 labelled tests. The distinction in Paper III is the necessity and randomized error of tests under its hidden-fragment query model. The residual cubic coloring problem remains open in the proposed approach. <a href="https://doi.org/10.1002/jgt.3190110104">Decomposition of snarks</a>.</p>
    <p>The 76,441 paper now credits the earlier witness. The pentagon-gluings paper credits the earlier classification of the four underlying graphs. <a href="https://math.univ-lyon1.fr/~mizony/SurErdos_Straus_2013a.pdf">Mizony and Gardes</a> · <a href="https://www.numdam.org/article/AIHPB_1967__3_4_433_0.pdf">Chartrand and Harary</a>.</p>
    <p><a href="paper-root-orbit-precision.html">Root-orbit precision</a> leads the selected research. Its general result is posed as a conjecture. The original PDFs remain available from the revised paper pages, along with the linked reader editions.</p>
  </div></main>`);
}
const pages = {'index.html':home(),'papers.html':archive(),'about.html':about(),'corrections.html':corrections()};
for (const rec of records) pages[permalink(rec)] = paper(rec);
for (const [name,content] of Object.entries(pages)) fs.writeFileSync(path.join(root,name),content.replace(/^[ \t]+$/gm,''),'utf8');
console.log('Built ' + shelf.length + ' catalogue entries, ' + records.length + ' editions and ' + Object.keys(pages).length + ' static pages.');
