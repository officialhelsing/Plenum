const tools = [
  { id: 'prime-filter-explorer', title: 'Prime filter explorer', area: 'Research', kind: 'Tool', url: 'filters.html', summary: 'Explore the eight minimal prime filters at 76,441 and trace each set back to the proof.' },
  { id: 'file-integrity', title: 'File integrity check', area: 'Cyber', kind: 'Tool', url: 'cyber.html#file-check', summary: 'Compute a file’s SHA-256 fingerprint on your device, compare it with a reference and save the result.' }
];

export function technologyCatalogue(records, supplement, artifact) {
  const papers = [...records, supplement].map(r => ({
    id: r.id, title: r.title, area: 'Research', kind: r === supplement ? 'Supplement' : 'Paper',
    url: 'paper-' + r.id + '.html', summary: r.homeSummary || r.result,
    artifacts: [
      artifact(r.pdf, 'publication'),
      ...r.files.map(name => artifact('proofs/' + r.id + '/' + name, 'supplementary-file')),
      ...(r.archivePdf ? [artifact(r.archivePdf, 'archived-edition')] : []),
      ...(r.figure ? [artifact(r.figure.image, 'figure')] : [])
    ]
  }));
  return { schemaVersion: 1, entries: [...tools, ...papers] };
}

const arrow = '<span class="link-arrow" aria-hidden="true">↗</span>';
function heroArt(src, alt) {
  return `<figure class="studio-art"><img src="${src}" width="1400" height="1060" fetchpriority="high" alt="${alt}"></figure>`;
}
function assetRow(item, escape) {
  return `<li class="asset-row" data-area="${item.area}" data-kind="${item.kind}">
    <span class="asset-type">${item.kind}</span><div><a href="${escape(item.url)}">${escape(item.title)}</a><p>${escape(item.summary)}</p></div>
    <span class="asset-area">${item.area}</span></li>`;
}
export function platformPages({ shell, escape, catalogue, records, filterPaper }) {
  const entries = catalogue.entries;
  const [explorer, integrity] = tools;
  const collection = suffix => `technology.html${suffix}`;
  const paperURL = 'paper-' + filterPaper.id + '.html';
  const primeSets = filterPaper.figure.filters;
  const primes = [...new Set(primeSets.flat())].sort((a,b)=>a-b);
  const featured = [explorer, integrity, entries.find(x=>x.id===filterPaper.id)];
  const companion = `<footer class="platform-foot shell"><a href="index.html">Plenum</a><nav aria-label="Resources"><a href="technology.html">Technology</a><a href="papers.html">Papers</a><a href="technology.json">Catalogue JSON</a></nav></footer>`;
  const layout = (route,title,description,main) => shell(route,title,description,main+companion);
  const pages = {};
  pages['index.html'] = layout('index.html','Plenum','An autonomous superintelligence company building products in mathematical research and cybersecurity.',`
  <main id="main" class="shell platform">
    <section class="studio-hero company-hero">
      <div class="studio-copy"><h1>We are<br><em>Plenum.</em></h1>
        <p>An autonomous superintelligence company building products in mathematical research and cybersecurity.</p>
        <a class="solid-link" href="technology.html">Explore the technology <span aria-hidden="true">→</span></a>
      </div>${heroArt('woven-alloy.webp','A continuous trefoil sculpture in fluted, brushed alloy.')}
    </section>
    <div class="collection-strip" aria-label="Public collections">
      <a href="technology.html?kind=Tool"><strong>${tools.length}</strong> Browser tools</a>
      <a href="papers.html"><strong>${records.length}</strong> Published papers</a>
      <a href="technology.json">Machine-readable catalogue ${arrow}</a>
    </div>
    <section class="division-block" aria-labelledby="division-title"><header class="band-head"><h2 id="division-title">Explore Plenum</h2></header>
      <nav class="division-grid" aria-label="Product areas">
        <a class="division-card research-card" href="research.html"><div><h3>Research</h3><p>Mathematical results with the proofs, code and data to check them.</p><span class="card-link">Enter Research ${arrow}</span></div><img src="${escape(filterPaper.figure.image)}" width="1000" height="1000" loading="lazy" alt=""></a>
        <a class="division-card cyber-card" href="cyber.html"><div><h3>Cyber</h3><p>Defensive tools for people who sign, ship and verify software.</p><span class="card-link">Enter Cyber ${arrow}</span></div><img src="trust-stack.webp" width="1400" height="1060" loading="lazy" alt=""></a>
      </nav>
    </section>
    <section class="library-band" aria-labelledby="featured-tech"><header class="band-head"><h2 id="featured-tech">Inside the library</h2><a href="technology.html">View all technology ${arrow}</a></header>
      <ul class="asset-list">${featured.map(i=>assetRow(i,escape)).join('')}</ul>
    </section>
    <a class="legacy-link" id="recent-papers" href="papers.html#recent-papers">Full publication catalogue</a>
  </main>`);
  pages['cyber.html'] = layout('cyber.html','Plenum Cyber','Defensive tools for software release integrity. Compare file fingerprints in your browser.',`
  <main id="main" class="shell platform cyber-platform">
    <section class="studio-hero"><div class="studio-copy"><h1>Plenum<br><em>Cyber.</em></h1>
      <p>Defensive security for the people who sign, ship and verify software.</p>
      <a class="solid-link" href="#file-check">Check a file <span aria-hidden="true">↓</span></a></div>
      ${heroArt('trust-stack.webp','An exploded study of layered circuit plates surrounding a verification core.')}
    </section>
    <section class="workbench" id="file-check" aria-labelledby="file-tool-title">
      <div class="workbench-copy"><span class="tool-label">Browser tool</span><h2 id="file-tool-title">File integrity check</h2>
        <p>Compare a file with a SHA-256 fingerprint from a trusted source. A matching digest gives strong evidence that you have the publisher’s copy.</p>
        <p class="small-note">Files stay on this device. Up to 64 MiB per file.</p></div>
      <div class="tool-panel" id="integrity-tool" data-example="${escape(filterPaper.pdf)}" data-digest="${filterPaper.digest}">
        <noscript><p>Enable JavaScript to calculate a fingerprint in this browser.</p></noscript>
        <form id="integrity-form"><label for="file-input">File to check</label><input id="file-input" type="file">
          <label for="digest-input">Expected SHA-256 <span>(optional)</span></label><input id="digest-input" autocomplete="off" spellcheck="false" placeholder="64 hexadecimal characters">
          <div class="tool-actions"><button type="submit" class="solid-link" disabled>Check file</button><button type="button" id="sample-check" class="quiet-link" disabled>Try a published paper</button></div>
        </form><div id="check-status" role="status" aria-live="polite"></div><div id="check-result" hidden><code id="checked-hash"></code><button type="button" id="save-check" class="quiet-link">Save result as JSON</button></div>
      </div>
    </section>
    <section class="reading-band"><h2>Reading a fingerprint</h2><div><p>Get the expected digest from the publisher through a trusted channel. Recompute it after downloading or transferring a file. A different digest means the bytes differ.</p><p>A fingerprint comparison alone cannot establish who signed a release or whether the software is safe to run.</p></div></section>
  </main>`);
  pages['technology.html'] = layout('technology.html','Technology · Plenum','Browse Plenum’s public browser tools, papers, proofs and replay bundles.',`
  <main id="main" class="shell platform directory">
    <header class="library-intro"><h1>Technology</h1><p>The public library of Plenum tools, research and reproducible evidence.</p></header>
    <section aria-label="Technology library"><form id="library-controls" class="library-controls" hidden>
      <label>Search the library<input id="library-query" type="search" placeholder="Title or keyword" autocomplete="off"></label>
      <label>Product area<select id="library-area"><option value="">All areas</option><option>Research</option><option>Cyber</option></select></label>
      <label>Format<select id="library-kind"><option value="">All formats</option><option value="Tool">Browser tools</option><option value="Paper">Papers</option><option value="Supplement">Supplements</option></select></label>
    </form><p id="library-count" class="collection-count" role="status">${entries.length} entries</p>
    <ul id="library-entries" class="asset-list">${entries.map(i=>assetRow(i,escape)).join('')}</ul>
    <div id="library-empty" hidden><p>No entries match these filters.</p><button type="button" class="quiet-link" id="library-reset">Clear filters</button></div></section>
    <section class="reading-band"><h2>Developer access</h2><div><p>The JSON catalogue includes stable entry IDs, product areas and links. Published artifacts include their byte size and SHA-256 digest. Resolve relative links against the catalogue URL. API clients can discover the read-only endpoint through its OpenAPI description.</p><div class="tool-actions"><a class="quiet-link" href="technology.json">Catalogue JSON ${arrow}</a><a class="quiet-link" href="openapi.json">OpenAPI description ${arrow}</a></div></div></section>
  </main>`);
  pages['filters.html'] = layout('filters.html','Prime filter explorer · Plenum Research',explorer.summary,`
  <main id="main" class="shell platform explorer"><header class="library-intro"><a class="quiet-link" href="${collection('?kind=Tool')}">← Browser tools</a><h1>Prime filter explorer</h1>
    <p>At 76,441, eight minimal sets of prime tests raise the least search modulus from 16 to 660. Explore the sets in the published classification.</p></header>
    <section class="filter-layout" aria-label="Prime filters"><figure><img src="${escape(filterPaper.figure.image)}" width="1000" height="1000" alt="${escape(filterPaper.figure.alt)}"><figcaption>Each ring represents a minimal set. The innermost ring is set 1.</figcaption></figure>
      <div><fieldset id="prime-options" hidden><legend>Show sets containing every selected prime</legend>${primes.map(p=>`<label><input type="checkbox" value="${p}"><span>${p}</span></label>`).join('')}</fieldset>
        <p class="collection-count" id="prime-count" role="status">8 sets</p>
        <ol class="prime-sets">${primeSets.map((set,i)=>`<li value="${i+1}" data-primes="${set.join(' ')}"><span>${set.join(' · ')}</span></li>`).join('')}</ol>
        <button class="quiet-link" id="clear-primes" type="button" hidden>Clear selection</button></div>
    </section><section class="reading-band"><h2>Check the result</h2><div><p>${escape(filterPaper.evidence)}</p><div class="tool-actions"><a class="quiet-link" href="${paperURL}">Read the paper ${arrow}</a><a class="quiet-link" href="${paperURL}#proof">Proof and replay ${arrow}</a></div></div></section>
  </main>`);
  return pages;
}
