import { arrow } from './edition.mjs';

// Only pair a picture with a paper after checking that the illustration fits it.
const selections = [
  {
    id: 'boolean-complexity-rigidity-iii', illustration: 'samples', kind: 'P vs NP series',
    series: {title: 'Boolean Complexity Rigidity III', day: '2026-12-28',
      pdf: 'monographs/boolean-complexity-rigidity-iii.pdf'},
    summary: 'Two programs can recover a hidden polynomial from noisy samples when a short program generates its seed in time. Common-Miss remains open.'
  },
  {
    id: 'branching-programs-for-large-circuit-size', illustration: 'branches', kind: 'Research',
    summary: 'When accepting paths reread few positions, unrestricted guessing halves the leading exponent for vertices. The edge exponent stays the same.'
  },
  {
    id: 'flat-bias-conjecture', illustration: 'cube', kind: 'Open conjecture',
    summary: 'Every nonzero shift must change at least half the colors. Can one color still cover more than three quarters of a flat?'
  }
];

const groups = ['0010, 1011', '0001, 1100'];
function field(patterns, index) {
  return `<div class="count-field">
            <canvas aria-hidden="true" data-population="${index}"></canvas>
            <strong>${608+index}</strong><span>Avoid ${patterns}</span>
          </div>`;
}
const diagrams = {
  words: `<div class="word-fields">${groups.map(field).join('\n          ')}</div>`,
  simplex: `<figure><canvas aria-hidden="true" data-diagram="simplex"></canvas><figcaption>2 singles + 6 pairs</figcaption></figure>`,
  bias: `<figure><canvas aria-hidden="true" data-diagram="bias"></canvas><figcaption>12 of 16 &nbsp;·&nbsp; 13 remains open</figcaption></figure>`
};

export function highlights({records, findings, escape, time, pdfLink, permalink, checkPath}) {
  const byId = new Map(records.map(r => [r.id, r]));
  function paper(id) {
    if (!byId.has(id)) throw Error('Missing highlight paper: ' + id);
    return byId.get(id);
  }
  const selected = selections.map(({id, illustration, kind, summary, series}) => {
    const rec = series || paper(id);
    if (series) checkPath(rec.pdf, /^monographs\/[a-z0-9-]+\.pdf$/);
    const title = escape(rec.title);
    const date = series
      ? `<time datetime="${series.day}">${new Date(series.day).toLocaleDateString('en-GB',{day:'numeric', month:'short', year:'numeric', timeZone:'UTC'})}</time>`
      : time(rec,true);
    const related = series
      ? '<a class="text-link" href="p-vs-np.html#monographs">Series</a>'
      : rec.files.length ? `<a class="text-link" href="${permalink(rec)}#proof" aria-label="Evidence for ${title}">Evidence</a>` : '';
    return `<article class="selected-paper" data-illustration="${illustration}">
          <canvas aria-hidden="true"></canvas>
          <div class="highlight-meta">${date} <span>${escape(kind)}</span></div>
          <h3><a href="${series ? rec.pdf : permalink(rec)}">${title}</a></h3>
          <p>${escape(summary)}</p>
          <div class="sample-links">${pdfLink(rec,'Read PDF','text-link')}${related}</div>
        </article>`;
  });

  if (!findings.length || new Set(findings.map(f=>f.paper)).size !== findings.length) throw Error('Missing or repeated findings');
  const stories = findings.map(({paper:id, diagram, kind, title, summary}) => {
    if (!Object.hasOwn(diagrams, diagram) || !kind || !title || !summary) throw Error('Incomplete finding: ' + id);
    const rec = paper(id);
    const bits = diagram === 'words' ? `<button type="button" data-bits="10" aria-pressed="false">10 bits</button>
              <button type="button" data-bits="11" aria-pressed="true">11 bits</button>` : '';
    return `<article class="brief-story" data-finding="${diagram}">
          <div class="brief-copy">
            <div class="highlight-meta">${escape(kind)}</div>
            <h3>${escape(title)}</h3>
            <p>${escape(summary)}</p>
            <div class="brief-controls" hidden>${bits}
              <button type="button" data-replay><span aria-hidden="true">↻</span> Replay</button>
            </div>
            <a class="text-link" href="${permalink(rec)}" aria-label="View paper: ${escape(rec.title)}">View paper ${arrow}</a>
          </div>
          ${diagrams[diagram]}
        </article>`;
  });

  return `    <section class="recent" aria-labelledby="recent-title">
      <link rel="stylesheet" href="highlights.css?v=1">
      <div class="section-head">
        <h2 id="recent-title">Selected research</h2>
        <div class="selection-tools">
          <button type="button" data-art-motion hidden>Pause illustrations</button>
          <a class="text-link" href="papers.html">All ${records.length} papers</a>
        </div>
      </div>
      <div class="selected-papers">
        ${selected.join('\n        ')}
      </div>
    </section>
    <section class="findings" id="findings" aria-labelledby="findings-title">
      <div class="section-head">
        <h2 id="findings-title">Findings in brief</h2>
        <button type="button" data-next-finding hidden>Next finding ${arrow}</button>
      </div>
      <div class="brief-stories" aria-live="polite">
        ${stories.join('\n        ')}
      </div>
      <script defer src="highlights.js?v=1"></script>
    </section>`;
}
