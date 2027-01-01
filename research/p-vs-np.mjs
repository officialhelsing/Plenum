// The curve shows the power of N only. The logarithmic loss matters at equality.
function exponentCurve() {
  const points = Array.from({length: 201}, (_, i) => {
    const j = 50 + i;
    return (i ? 'L' : 'M') + (i / 2) + ',' + (100 - 5000 / j).toFixed(3);
  });
  return points.join(' ');
}

const monographs = [
  ['I', 'A Sufficient-Condition Approach to P versus NP', 31],
  ['II', 'Deductive Compression and Hardness Transfer', 30],
  ['III', 'Semantic Compression and Computational Necessity', 102],
  ['IV', 'Simultaneous Splicing and Deterministic Recovery', 38],
];

function monographSeries() {
  return `<section class="monographs" id="monographs" aria-labelledby="series-title">
      <h2 id="series-title">The Meta</h2>
      <h3 class="saga-heading">Robust Witness Magnification</h3>
      <p class="series-about">This completed five-volume series traces our hardness-magnification approach to P ≠ NP, culminating in Volume V’s pivot to full MCSP calibration, Boolean circuit lower bounds, and the arithmetic-to-Boolean bridge.</p>
      <ol class="volumes">
        ${monographs.map(([vol, title, pages]) => `<li>
          <a class="volume" href="monographs/robust-witness-magnification-${vol.toLowerCase()}.pdf" target="_blank" rel="noopener" aria-label="Volume ${vol}. ${title}. Read PDF, ${pages} pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">${vol}</div>
              <img class="cover-figure" src="monographs/figures/rwm-${vol.toLowerCase()}.svg" width="400" height="320" alt="">
              <div class="series-name">Robust Witness<br>Magnification</div>
            </div>
            <div class="volume-text">
              <h3>${title}</h3>
              <div class="volume-meta"><span>Vol. ${vol} &nbsp;·&nbsp; ${pages} pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>`).join('')}<li>
          <a class="volume" href="monographs/robust-witness-magnification-v.pdf" target="_blank" rel="noopener" aria-label="Volume V. Arithmetic Bounds and Boolean Transfer. Read PDF, 26 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">V</div>
              <img class="cover-figure" src="monographs/figures/rwm-v.svg" width="400" height="320" alt="">
              <div class="series-name">Robust Witness<br>Magnification</div>
            </div>
            <div class="volume-text">
              <h3>Arithmetic Bounds and Boolean Transfer</h3>
              <div class="volume-meta"><span>Vol. V &nbsp;·&nbsp; 26 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>
      </ol>
          <h3 class="saga-heading saga-next">Boolean Complexity Rigidity</h3>
      <p class="series-about">How much of a truth table must a machine remember to decide whether a small circuit generates it? Volume II bounds the memory needed for a single pass. Volume III shows which hidden polynomials two fixed programs can recover from binary samples. Volume IV gives a rank condition that would force every eligible pair of programs to miss the same seed. Volume V shows why counting paths from the samples to the answer cannot tell us how much information the machine carried. It closes the series by asking which work every correct program must do, even when it can reuse earlier results. Common-Miss and the running-time question in Volume I remain open.</p>
      <ol class="volumes bcr-volumes">
        <li>
          <a class="volume" href="monographs/boolean-complexity-rigidity-i.pdf" target="_blank" rel="noopener" aria-label="Boolean Complexity Rigidity, Volume I. Streaming Barriers and Exact Circuit Thresholds. Read PDF, 23 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">I</div>
              <img class="cover-figure" src="monographs/figures/bcr-i.svg" width="400" height="320" alt="">
              <div class="series-name">Boolean Complexity<br>Rigidity</div>
            </div>
            <div class="volume-text">
              <h3>Streaming Barriers and Exact Circuit Thresholds</h3>
              <div class="volume-meta"><span>Vol. I &nbsp;·&nbsp; 23 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>
        <li>
          <a class="volume" href="monographs/boolean-complexity-rigidity-ii.pdf" target="_blank" rel="noopener" aria-label="Boolean Complexity Rigidity, Volume II. The Space Cost of One-Pass Circuit Recognition. Read PDF, 14 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">II</div>
              <img class="cover-figure" src="monographs/figures/bcr-ii.svg" width="400" height="320" alt="">
              <div class="series-name">Boolean Complexity<br>Rigidity</div>
            </div>
            <div class="volume-text">
              <h3>The Space Cost of One-Pass Circuit Recognition</h3>
              <div class="volume-meta"><span>Vol. II &nbsp;·&nbsp; 14 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>
        <li>
          <a class="volume" href="monographs/boolean-complexity-rigidity-iii.pdf" target="_blank" rel="noopener" aria-label="Boolean Complexity Rigidity, Volume III. Recovering Short Descriptions from Binary Samples. Read PDF, 18 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">III</div>
              <img class="cover-figure" src="monographs/figures/bcr-iii.svg" width="400" height="320" alt="">
              <div class="series-name">Boolean Complexity<br>Rigidity</div>
            </div>
            <div class="volume-text">
              <h3>Recovering Short Descriptions from Binary Samples</h3>
              <div class="volume-meta"><span>Vol. III &nbsp;·&nbsp; 18 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>
        <li>
          <a class="volume" href="monographs/boolean-complexity-rigidity-iv.pdf" target="_blank" rel="noopener" aria-label="Boolean Complexity Rigidity, Volume IV. A Rank Criterion for Simultaneous Failure. Read PDF, 15 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">IV</div>
              <img class="cover-figure" src="monographs/figures/bcr-iv.svg" width="400" height="320" alt="">
              <div class="series-name">Boolean Complexity<br>Rigidity</div>
            </div>
            <div class="volume-text">
              <h3>A Rank Criterion for Simultaneous Failure</h3>
              <div class="volume-meta"><span>Vol. IV &nbsp;·&nbsp; 15 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>
        <li>
          <a class="volume" href="monographs/boolean-complexity-rigidity-v.pdf" target="_blank" rel="noopener" aria-label="Boolean Complexity Rigidity, Volume V. Every Path Before Recovery. Read PDF, 18 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">V</div>
              <img class="cover-figure" src="monographs/figures/bcr-v.svg" width="400" height="320" alt="">
              <div class="series-name">Boolean Complexity<br>Rigidity</div>
            </div>
            <div class="volume-text">
              <h3>Every Path Before Recovery</h3>
              <div class="volume-meta"><span>Vol. V &nbsp;·&nbsp; 18 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
            </div>
          </a>
        </li>
      </ol>
      <h3 class="saga-heading saga-next">The Cost of Exact Recovery</h3>
      <p class="series-about">Which moves help a machine recover the hidden coefficients? For one explicit table, almost every seed in the experiment forces each successful pair of programs to make exponentially many moves that carry new signals. The clock allows far more moves. Common-Miss remains open.</p>
      <ol class="volumes recovery-volumes">
        <li>
          <a class="volume" href="monographs/cost-of-exact-recovery-i.pdf" target="_blank" rel="noopener" aria-label="The Cost of Exact Recovery, Volume I. Movement Before the First Independent Outputs. Read PDF, 11 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">I</div>
              <img class="cover-figure" src="monographs/figures/recovery-i.svg" width="400" height="320" alt="">
              <div class="series-name">The Cost of<br>Exact Recovery</div>
            </div>
            <div class="volume-text">
              <h3>Movement Before the First Independent Outputs</h3>
              <div class="volume-meta"><span>Vol. I &nbsp;·&nbsp; 11 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">→</span></span></div>
            </div>
          </a>
        </li>
      </ol>
    </section>`;
}

import { readingNav } from './edition.mjs';
export function strategyPage() {
  return `
  <main class="shell problem" id="main">
    <section class="problem-hero" aria-labelledby="problem-title">
      <div class="problem-intro">
        <p class="problem-status"><span aria-hidden="true"></span>Open problem</p>
        <h1 id="problem-title">P <i>vs</i> NP</h1>
        <p class="problem-question">If a solution is easy to check, must it also be easy to find?</p>
        <a class="problem-jump" href="#gap">Explore <span aria-hidden="true">↓</span></a>
      </div>
      <button class="search-tree" type="button" aria-label="Highlight another of the 1,024 paths through the search tree">
        <canvas id="search-tree" aria-hidden="true"></canvas>
        <span class="path-hint" aria-hidden="true">Trace another path</span>
      </button>
    </section>

    ${readingNav()}
    <section class="problem-section gap-section" id="gap" aria-labelledby="gap-title">
      <h2 id="gap-title">The gap</h2>
      <div class="problem-text">
        <p class="problem-lead">Our candidate bound weakens just where the argument needs it most.</p>
        <p>We’re investigating a lower bound of <span class="math">Ω(Ns / (log₂ N)³)</span>. It still needs independent review. Even if it holds, its leading exponent is only <span class="math">1 + 1/J</span>. Increase <var>J</var> and that exponent falls toward 1.</p>
      </div>
      <figure class="gap-figure" aria-labelledby="gap-caption">
        <div class="gap-chart" aria-hidden="true">
          <span class="scale-top">1.020</span><span class="scale-mid">1.010</span><span class="scale-bottom">1.000</span>
          <span class="target-label">Target</span>
          <svg viewBox="0 0 100 100" preserveAspectRatio="none">
            <path class="guide" d="M0 0 H100 M0 100 H100"/>
            <path class="target" d="M0 50 H100"/>
            <path class="curve" d="${exponentCurve()}"/>
          </svg>
          <span class="trace"></span><span class="point"></span>
          <span class="tick t1">50</span><span class="tick t2">100</span><span class="tick t3">150</span><span class="tick t4">200</span><span class="tick t5">250</span>
        </div>
        <div class="gap-control">
          <label for="threshold">Threshold parameter <output id="j-value" for="threshold">J = 100</output></label>
          <input type="range" id="threshold" min="50" max="250" step="1" value="100" aria-describedby="gap-caption">
          <p class="power">N<sup id="power">1.010</sup></p>
          <p id="explanation" aria-live="polite">The powers match at J = 100. Dividing by the logarithmic factor leaves the bound too small to rule out the target time.</p>
        </div>
        <figcaption id="gap-caption">Leading exponent of the candidate lower bound as <var>J</var> changes. The dashed line marks 1.01. The curve omits the logarithmic divisor.</figcaption>
      </figure>
    </section>

    ${monographSeries()}

    <section class="problem-section reading" id="strategy" aria-labelledby="strategy-title">
      <div class="reading-intro">
        <h2 id="strategy-title">Our strategy</h2>
        <p class="reading-question">How hard is it to recognize a simple rule in a long string of bits?</p>
      </div>
      <div class="problem-text">
        <p>Given a circuit and a list of bits, you can run the circuit at each address and check its output against the list. Now take away the circuit.</p>
        <p>Can any circuit within a given size limit produce that list? This is the <strong>Minimum Circuit Size Problem</strong> (MCSP). Through <a href="#sources">hardness magnification</a>, a time lower bound for machines that read the list just once could settle P vs NP.</p>
      </div>
      <details class="problem-note problem-text">
        <summary>What do P and NP mean?</summary>
        <p><strong>P</strong> contains the yes-or-no problems a deterministic algorithm can solve in polynomial time. <strong>NP</strong> contains those for which every yes answer has a short certificate that can be checked in polynomial time. No certificate can pass for a no answer.</p>
        <p>Every problem in P is in NP. To separate them, it would suffice to show that one problem in NP lies outside P. Our argument starts by asking what would follow if P = NP.</p>
      </details>
    </section>

    <section class="problem-section argument" id="argument" aria-labelledby="argument-title">
      <h2 id="argument-title">The argument</h2>
      <ol class="reasoning problem-text">
        <li>
          <h3>Assume P = NP</h3>
          <p>As the bits arrive, the machine keeps a small circuit that matches the list so far. Under this assumption, it can efficiently find a replacement when needed, or determine that none exists, without rereading the input.</p>
        </li>
        <li>
          <h3>Bound the running time</h3>
          <p>For a table of <var>N</var> bits and a limit of <var>s</var> gates, the algorithm takes <var>N</var> times a fixed polynomial in <var>s</var>. Set <span class="math">s = ⌊N<sup>1/J</sup>⌋</span>. For sufficiently large fixed <var>J</var>, the computation fits within <span class="math">O(N<sup>1.01</sup>)</span> steps.</p>
        </li>
        <li>
          <h3>Rule out that speed</h3>
          <p>This step is open. For arbitrarily large fixed values of <var>J</var>, we need to rule out every exact machine in this model that meets the time bound. That would contradict the starting assumption and prove <span class="math">P ≠ NP</span>.</p>
        </li>
      </ol>
      <details class="problem-note problem-text">
        <summary>The precise target</summary>
        <p>For an integer <var>r</var>, the input is a truth table of length <span class="math">N = 2<sup>r</sup></span> in lexicographic order. Count binary AND and OR gates and unary NOT gates, with unrestricted reuse of wires. A yes instance has a circuit with at most <var>s</var> gates.</p>
        <p>Fix <var>J</var> independently of the input length. The machine is uniform and deterministic, with a one-way read-only input head that may pause, one two-way read/write work tape and a fixed finite alphabet. It must answer correctly on every table.</p>
        <p>For an unbounded set of fixed integers <var>J</var>, we seek to show that every such exact machine exceeds any proposed constant multiple of <span class="math">N<sup>1.01</sup></span> on some tables at arbitrarily large lengths. When the machine replaces its circuit, it can check agreement with the previous circuit on all earlier addresses without reading those bits again. The degree of the conditional polynomial is unknown. Choosing <var>J</var> after that degree is fixed is what makes the contradiction work.</p>
      </details>
    </section>

    <section class="problem-section reading" id="next" aria-labelledby="next-title">
      <div class="reading-intro">
        <h2 id="next-title">The next test</h2>
        <p class="reading-question">Can we exchange pieces of two computations without the machine noticing?</p>
      </div>
      <div class="problem-text">
        <p>Volume IV shows that a machine running too quickly on a particular family of tables would accept too many inputs. We can swap stretches of different accepting runs while keeping their boundaries fixed. The resulting tables outnumber those that small circuits can generate.</p>
        <p>The same volume gives a deterministic algorithm that recovers a hidden polynomial from the full table. It beats the proposed time limit for this family. The next question is how to force a longer search when the machine can read every bit.</p>
      </div>
      <details class="problem-note problem-text">
        <summary>A second route through hidden witnesses</summary>
        <p>In a separate construction, a hidden seed generates a table. A short list of observations can identify the seed uniquely, yet uniqueness alone says little about the time needed to recover it.</p>
        <p>A machine can make all the trips needed to connect the samples to the answer before it starts recovering the seed. The challenge is to show that, at arbitrarily large lengths, one public table and one seed defeat every allowed pair of programs.</p>
      </details>
    </section>

    <section class="problem-section sources" id="sources" aria-labelledby="sources-title">
      <h2 id="sources-title">Foundations</h2>
      <div class="problem-text">
        <a href="https://www.claymath.org/millennium/p-vs-np/"><span>Clay Mathematics Institute</span>P vs NP</a>
        <a href="https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf"><span>McKay, Murray &amp; Williams · STOC 2019</span>Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes</a>
        <a href="https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/#page=23"><span>Cheraghchi, Hirahara, Myrisiotis &amp; Yoshida · Theorem 47</span>One-Tape Turing Machine and Branching Program Lower Bounds for MCSP</a>
      </div>
    </section>
  </main>
  <script defer src="p-vs-np.js?v=sections-1"></script>`;
}
