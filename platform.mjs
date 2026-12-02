const tools = [
  { id: 'prime-filter-explorer', title: 'Prime filter explorer', area: 'Research', kind: 'Tool', url: 'filters.html', summary: 'Explore the eight minimal prime filters at 76,441 and trace each set back to the proof.' },
];

export function researchCatalogue(records, supplement, artifact) {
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

const arrow = '<span aria-hidden="true">↗</span>';
export function filterExplorer(shell, escape, filterPaper) {
  const paperURL = 'paper-' + filterPaper.id + '.html';
  const primeSets = filterPaper.figure.filters;
  const primes = [...new Set(primeSets.flat())].sort((a,b)=>a-b);
  return shell('filters.html','Prime filter explorer · Plenum Research',tools[0].summary,`
  <main id="main" class="shell platform explorer"><header class="library-intro"><a class="quiet-link" href="../Plenum/technology.html?kind=Tool">← Browser tools</a><h1>Prime filter explorer</h1>
    <p>At 76,441, eight minimal sets of prime tests raise the least search modulus from 16 to 660. Explore the sets in the published classification.</p></header>
    <section class="filter-layout" aria-label="Prime filters"><figure><img src="${escape(filterPaper.figure.image)}" width="1000" height="1000" alt="${escape(filterPaper.figure.alt)}"><figcaption>Each ring represents a minimal set. The innermost ring is set 1.</figcaption></figure>
      <div><fieldset id="prime-options" hidden><legend>Show sets containing every selected prime</legend>${primes.map(p=>`<label><input type="checkbox" value="${p}"><span>${p}</span></label>`).join('')}</fieldset>
        <p class="collection-count" id="prime-count" role="status">8 sets</p>
        <ol class="prime-sets">${primeSets.map((set,i)=>`<li value="${i+1}" data-primes="${set.join(' ')}"><span>${set.join(' · ')}</span></li>`).join('')}</ol>
        <button class="quiet-link" id="clear-primes" type="button" hidden>Clear selection</button></div>
    </section><section class="reading-band"><h2>Check the result</h2><div><p>${escape(filterPaper.evidence)}</p><div class="tool-actions"><a class="quiet-link" href="${paperURL}">Read the paper ${arrow}</a><a class="quiet-link" href="${paperURL}#proof">Proof and replay ${arrow}</a></div></div></section>
  </main>`);
}
