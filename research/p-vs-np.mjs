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

// Each plate is a family of ellipses projected onto the same square.
function engraving(index) {
  const count = 112;
  const rings = Array.from({length:count}, (_, k) => {
    const t = 2 * Math.PI * k / count;
    const [x, y, rx, ry, angle] = [
      [52*Math.cos(t), 44*Math.sin(t), 61+18*Math.sin(2*t), 28, 0.5*t+0.45],
      [58*Math.sin(t), 32*Math.sin(2*t), 59+14*Math.cos(2*t), 25+6*Math.cos(t), 0.9*Math.cos(t)-0.34],
      [52*Math.cos(t), 54*Math.sin(t), 52+14*Math.cos(3*t), 34+11*Math.sin(3*t), 2.5*t+0.2],
      [56*Math.cos(t), 48*Math.sin(t), 52+13*Math.cos(2*t), 25+10*Math.sin(3*t), 1.5*t+0.55],
    ][index];
    const f = n => Number(n.toFixed(2));
    return `<ellipse rx="${f(rx)}" ry="${f(ry)}" transform="translate(${f(x)} ${f(y)}) rotate(${f(angle*180/Math.PI)})"/>`;
  });
  return `<svg viewBox="-128 -128 256 256" fill="none" stroke="currentColor" stroke-width=".6" stroke-opacity=".66" aria-hidden="true">${rings.join('')}</svg>`;
}

function monographSeries() {
  return `<section class="monographs" id="monographs" aria-labelledby="series-title">
      <h2 id="series-title">The Meta</h2>
      <h3 class="saga-heading">Robust Witness Magnification</h3>
      <p class="series-about">This completed five-volume series traces our hardness-magnification approach to P ≠ NP, culminating in Volume V’s pivot to full MCSP calibration, Boolean circuit lower bounds, and the arithmetic-to-Boolean bridge.</p>
      <ol class="volumes">
        ${monographs.map(([vol, title, pages], i) => `<li>
          <a class="volume" href="monographs/robust-witness-magnification-${vol.toLowerCase()}.pdf" target="_blank" rel="noopener" aria-label="Volume ${vol}. ${title}. Read PDF, ${pages} pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">${vol}</div>
              ${engraving(i)}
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
              <svg viewBox="-128 -128 256 256" fill="none" stroke="currentColor" stroke-width=".6" stroke-opacity=".66" aria-hidden="true"><ellipse rx="64.00" ry="28.00" transform="translate(58.00 0.00) rotate(21.00)"/><ellipse rx="64.97" ry="27.96" transform="translate(57.79 0.89) rotate(29.44)"/><ellipse rx="65.89" ry="27.83" transform="translate(57.15 1.84) rotate(37.88)"/><ellipse rx="66.69" ry="27.62" transform="translate(56.11 2.89) rotate(46.31)"/><ellipse rx="67.33" ry="27.33" transform="translate(54.70 4.10) rotate(54.75)"/><ellipse rx="67.77" ry="26.96" transform="translate(52.95 5.50) rotate(63.19)"/><ellipse rx="67.98" ry="26.54" transform="translate(50.91 7.12) rotate(71.63)"/><ellipse rx="67.96" ry="26.06" transform="translate(48.64 9.00) rotate(80.06)"/><ellipse rx="67.70" ry="25.53" transform="translate(46.19 11.13) rotate(88.50)"/><ellipse rx="67.21" ry="24.97" transform="translate(43.64 13.53) rotate(96.94)"/><ellipse rx="66.54" ry="24.39" transform="translate(41.03 16.18) rotate(105.38)"/><ellipse rx="65.71" ry="23.80" transform="translate(38.44 19.05) rotate(113.81)"/><ellipse rx="64.78" ry="23.22" transform="translate(35.92 22.12) rotate(122.25)"/><ellipse rx="63.80" ry="22.65" transform="translate(33.51 25.34) rotate(130.69)"/><ellipse rx="62.84" ry="22.11" transform="translate(31.26 28.66) rotate(139.13)"/><ellipse rx="61.94" ry="21.62" transform="translate(29.20 32.02) rotate(147.56)"/><ellipse rx="61.17" ry="21.17" transform="translate(27.36 35.36) rotate(156.00)"/><ellipse rx="60.57" ry="20.79" transform="translate(25.73 38.61) rotate(164.44)"/><ellipse rx="60.17" ry="20.47" transform="translate(24.33 41.71) rotate(172.88)"/><ellipse rx="60.00" ry="20.23" transform="translate(23.13 44.60) rotate(181.31)"/><ellipse rx="60.08" ry="20.08" transform="translate(22.12 47.23) rotate(189.75)"/><ellipse rx="60.38" ry="20.00" transform="translate(21.26 49.54) rotate(198.19)"/><ellipse rx="60.91" ry="20.02" transform="translate(20.51 51.49) rotate(206.63)"/><ellipse rx="61.62" ry="20.12" transform="translate(19.82 53.05) rotate(215.06)"/><ellipse rx="62.47" ry="20.30" transform="translate(19.13 54.19) rotate(223.50)"/><ellipse rx="63.41" ry="20.57" transform="translate(18.41 54.92) rotate(231.94)"/><ellipse rx="64.39" ry="20.91" transform="translate(17.58 55.24) rotate(240.38)"/><ellipse rx="65.35" ry="21.31" transform="translate(16.59 55.15) rotate(248.81)"/><ellipse rx="66.22" ry="21.78" transform="translate(15.41 54.70) rotate(257.25)"/><ellipse rx="66.96" ry="22.29" transform="translate(13.99 53.90) rotate(265.69)"/><ellipse rx="67.53" ry="22.84" transform="translate(12.29 52.82) rotate(274.13)"/><ellipse rx="67.88" ry="23.41" transform="translate(10.30 51.50) rotate(282.56)"/><ellipse rx="68.00" ry="24.00" transform="translate(8.00 50.00) rotate(291.00)"/><ellipse rx="67.88" ry="24.59" transform="translate(5.39 48.38) rotate(299.44)"/><ellipse rx="67.53" ry="25.16" transform="translate(2.49 46.70) rotate(307.88)"/><ellipse rx="66.96" ry="25.71" transform="translate(-0.68 45.01) rotate(316.31)"/><ellipse rx="66.22" ry="26.22" transform="translate(-4.10 43.38) rotate(324.75)"/><ellipse rx="65.35" ry="26.69" transform="translate(-7.70 41.85) rotate(333.19)"/><ellipse rx="64.39" ry="27.09" transform="translate(-11.45 40.46) rotate(341.63)"/><ellipse rx="63.41" ry="27.43" transform="translate(-15.28 39.23) rotate(350.06)"/><ellipse rx="62.47" ry="27.70" transform="translate(-19.13 38.19) rotate(358.50)"/><ellipse rx="61.62" ry="27.88" transform="translate(-22.94 37.35) rotate(366.94)"/><ellipse rx="60.91" ry="27.98" transform="translate(-26.63 36.71) rotate(375.38)"/><ellipse rx="60.38" ry="28.00" transform="translate(-30.15 36.23) rotate(383.81)"/><ellipse rx="60.08" ry="27.92" transform="translate(-33.44 35.92) rotate(392.25)"/><ellipse rx="60.00" ry="27.77" transform="translate(-36.44 35.72) rotate(400.69)"/><ellipse rx="60.17" ry="27.53" transform="translate(-39.11 35.59) rotate(409.13)"/><ellipse rx="60.57" ry="27.21" transform="translate(-41.42 35.49) rotate(417.56)"/><ellipse rx="61.17" ry="26.83" transform="translate(-43.36 35.36) rotate(426.00)"/><ellipse rx="61.94" ry="26.38" transform="translate(-44.89 35.14) rotate(434.44)"/><ellipse rx="62.84" ry="25.89" transform="translate(-46.04 34.78) rotate(442.88)"/><ellipse rx="63.80" ry="25.35" transform="translate(-46.81 34.23) rotate(451.31)"/><ellipse rx="64.78" ry="24.78" transform="translate(-47.23 33.44) rotate(459.75)"/><ellipse rx="65.71" ry="24.20" transform="translate(-47.33 32.36) rotate(468.19)"/><ellipse rx="66.54" ry="23.61" transform="translate(-47.16 30.96) rotate(476.63)"/><ellipse rx="67.21" ry="23.03" transform="translate(-46.76 29.22) rotate(485.06)"/><ellipse rx="67.70" ry="22.47" transform="translate(-46.19 27.13) rotate(493.50)"/><ellipse rx="67.96" ry="21.94" transform="translate(-45.52 24.69) rotate(501.94)"/><ellipse rx="67.98" ry="21.46" transform="translate(-44.79 21.91) rotate(510.38)"/><ellipse rx="67.77" ry="21.04" transform="translate(-44.06 18.80) rotate(518.81)"/><ellipse rx="67.33" ry="20.67" transform="translate(-43.38 15.41) rotate(527.25)"/><ellipse rx="66.69" ry="20.38" transform="translate(-42.81 11.78) rotate(535.69)"/><ellipse rx="65.89" ry="20.17" transform="translate(-42.37 7.96) rotate(544.13)"/><ellipse rx="64.97" ry="20.04" transform="translate(-42.09 4.01) rotate(552.56)"/><ellipse rx="64.00" ry="20.00" transform="translate(-42.00 0.00) rotate(561.00)"/><ellipse rx="63.03" ry="20.04" transform="translate(-42.09 -4.01) rotate(569.44)"/><ellipse rx="62.11" ry="20.17" transform="translate(-42.37 -7.96) rotate(577.88)"/><ellipse rx="61.31" ry="20.38" transform="translate(-42.81 -11.78) rotate(586.31)"/><ellipse rx="60.67" ry="20.67" transform="translate(-43.38 -15.41) rotate(594.75)"/><ellipse rx="60.23" ry="21.04" transform="translate(-44.06 -18.80) rotate(603.19)"/><ellipse rx="60.02" ry="21.46" transform="translate(-44.79 -21.91) rotate(611.63)"/><ellipse rx="60.04" ry="21.94" transform="translate(-45.52 -24.69) rotate(620.06)"/><ellipse rx="60.30" ry="22.47" transform="translate(-46.19 -27.13) rotate(628.50)"/><ellipse rx="60.79" ry="23.03" transform="translate(-46.76 -29.22) rotate(636.94)"/><ellipse rx="61.46" ry="23.61" transform="translate(-47.16 -30.96) rotate(645.38)"/><ellipse rx="62.29" ry="24.20" transform="translate(-47.33 -32.36) rotate(653.81)"/><ellipse rx="63.22" ry="24.78" transform="translate(-47.23 -33.44) rotate(662.25)"/><ellipse rx="64.20" ry="25.35" transform="translate(-46.81 -34.23) rotate(670.69)"/><ellipse rx="65.16" ry="25.89" transform="translate(-46.04 -34.78) rotate(679.13)"/><ellipse rx="66.06" ry="26.38" transform="translate(-44.89 -35.14) rotate(687.56)"/><ellipse rx="66.83" ry="26.83" transform="translate(-43.36 -35.36) rotate(696.00)"/><ellipse rx="67.43" ry="27.21" transform="translate(-41.42 -35.49) rotate(704.44)"/><ellipse rx="67.83" ry="27.53" transform="translate(-39.11 -35.59) rotate(712.88)"/><ellipse rx="68.00" ry="27.77" transform="translate(-36.44 -35.72) rotate(721.31)"/><ellipse rx="67.92" ry="27.92" transform="translate(-33.44 -35.92) rotate(729.75)"/><ellipse rx="67.62" ry="28.00" transform="translate(-30.15 -36.23) rotate(738.19)"/><ellipse rx="67.09" ry="27.98" transform="translate(-26.63 -36.71) rotate(746.63)"/><ellipse rx="66.38" ry="27.88" transform="translate(-22.94 -37.35) rotate(755.06)"/><ellipse rx="65.53" ry="27.70" transform="translate(-19.13 -38.19) rotate(763.50)"/><ellipse rx="64.59" ry="27.43" transform="translate(-15.28 -39.23) rotate(771.94)"/><ellipse rx="63.61" ry="27.09" transform="translate(-11.45 -40.46) rotate(780.38)"/><ellipse rx="62.65" ry="26.69" transform="translate(-7.70 -41.85) rotate(788.81)"/><ellipse rx="61.78" ry="26.22" transform="translate(-4.10 -43.38) rotate(797.25)"/><ellipse rx="61.04" ry="25.71" transform="translate(-0.68 -45.01) rotate(805.69)"/><ellipse rx="60.47" ry="25.16" transform="translate(2.49 -46.70) rotate(814.13)"/><ellipse rx="60.12" ry="24.59" transform="translate(5.39 -48.38) rotate(822.56)"/><ellipse rx="60.00" ry="24.00" transform="translate(8.00 -50.00) rotate(831.00)"/><ellipse rx="60.12" ry="23.41" transform="translate(10.30 -51.50) rotate(839.44)"/><ellipse rx="60.47" ry="22.84" transform="translate(12.29 -52.82) rotate(847.88)"/><ellipse rx="61.04" ry="22.29" transform="translate(13.99 -53.90) rotate(856.31)"/><ellipse rx="61.78" ry="21.78" transform="translate(15.41 -54.70) rotate(864.75)"/><ellipse rx="62.65" ry="21.31" transform="translate(16.59 -55.15) rotate(873.19)"/><ellipse rx="63.61" ry="20.91" transform="translate(17.58 -55.24) rotate(881.63)"/><ellipse rx="64.59" ry="20.57" transform="translate(18.41 -54.92) rotate(890.06)"/><ellipse rx="65.53" ry="20.30" transform="translate(19.13 -54.19) rotate(898.50)"/><ellipse rx="66.38" ry="20.12" transform="translate(19.82 -53.05) rotate(906.94)"/><ellipse rx="67.09" ry="20.02" transform="translate(20.51 -51.49) rotate(915.38)"/><ellipse rx="67.62" ry="20.00" transform="translate(21.26 -49.54) rotate(923.81)"/><ellipse rx="67.92" ry="20.08" transform="translate(22.12 -47.23) rotate(932.25)"/><ellipse rx="68.00" ry="20.23" transform="translate(23.13 -44.60) rotate(940.69)"/><ellipse rx="67.83" ry="20.47" transform="translate(24.33 -41.71) rotate(949.13)"/><ellipse rx="67.43" ry="20.79" transform="translate(25.73 -38.61) rotate(957.56)"/><ellipse rx="66.83" ry="21.17" transform="translate(27.36 -35.36) rotate(966.00)"/><ellipse rx="66.06" ry="21.62" transform="translate(29.20 -32.02) rotate(974.44)"/><ellipse rx="65.16" ry="22.11" transform="translate(31.26 -28.66) rotate(982.88)"/><ellipse rx="64.20" ry="22.65" transform="translate(33.51 -25.34) rotate(991.31)"/><ellipse rx="63.22" ry="23.22" transform="translate(35.92 -22.12) rotate(999.75)"/><ellipse rx="62.29" ry="23.80" transform="translate(38.44 -19.05) rotate(1008.19)"/><ellipse rx="61.46" ry="24.39" transform="translate(41.03 -16.18) rotate(1016.63)"/><ellipse rx="60.79" ry="24.97" transform="translate(43.64 -13.53) rotate(1025.06)"/><ellipse rx="60.30" ry="25.53" transform="translate(46.19 -11.13) rotate(1033.50)"/><ellipse rx="60.04" ry="26.06" transform="translate(48.64 -9.00) rotate(1041.94)"/><ellipse rx="60.02" ry="26.54" transform="translate(50.91 -7.12) rotate(1050.38)"/><ellipse rx="60.23" ry="26.96" transform="translate(52.95 -5.50) rotate(1058.81)"/><ellipse rx="60.67" ry="27.33" transform="translate(54.70 -4.10) rotate(1067.25)"/><ellipse rx="61.31" ry="27.62" transform="translate(56.11 -2.89) rotate(1075.69)"/><ellipse rx="62.11" ry="27.83" transform="translate(57.15 -1.84) rotate(1084.13)"/><ellipse rx="63.03" ry="27.96" transform="translate(57.79 -0.89) rotate(1092.56)"/></svg>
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
      <p class="series-about">How much of a truth table must a machine remember to decide whether a small circuit generates it? Volume II proves a lower bound on memory for a single pass. The running-time question in Volume I, Open Problem 10.1, remains open.</p>
      <ol class="volumes bcr-volumes">
        <li>
          <a class="volume" href="monographs/boolean-complexity-rigidity-i.pdf" target="_blank" rel="noopener" aria-label="Boolean Complexity Rigidity, Volume I. Streaming Barriers and Exact Circuit Thresholds. Read PDF, 23 pages, opens in a new tab.">
            <div class="book" aria-hidden="true">
              <div class="imprint">Plenum <i>Research</i></div>
              <div class="numeral">I</div>
              <svg viewBox="-128 -128 256 256" fill="none" stroke="currentColor" stroke-width=".8" stroke-opacity=".68" aria-hidden="true"><g transform="rotate(-28) scale(.94)"><path d="M -86.00 -88 Q -86 -44 -86.00 0 T -86.00 88"/><path d="M -88 -86.00 Q -44 -86 0 -86.00 T 88 -86.00"/><path d="M -71.67 -88 Q -66.49000000000001 -44 -71.67 0 T -71.67 88"/><path d="M -88 -71.67 Q -44 -76.85 0 -71.67 T 88 -71.67"/><path d="M -57.33 -88 Q -47.33 -44 -57.33 0 T -57.33 88"/><path d="M -88 -57.33 Q -44 -67.33 0 -57.33 T 88 -57.33"/><path d="M -43.00 -88 Q -28.86 -44 -43.00 0 T -43.00 88"/><path d="M -88 -43.00 Q -44 -57.14 0 -43.00 T 88 -43.00"/><path d="M -28.67 -88 Q -11.350000000000001 -44 -28.67 0 T -28.67 88"/><path d="M -88 -28.67 Q -44 -45.99 0 -28.67 T 88 -28.67"/><path d="M -14.33 -88 Q 4.99 -44 -14.33 0 T -14.33 88"/><path d="M -88 -14.33 Q -44 -33.65 0 -14.33 T 88 -14.33"/><path d="M 0.00 -88 Q 20 -44 0.00 0 T 0.00 88"/><path d="M -88 0.00 Q -44 -20 0 0.00 T 88 0.00"/><path d="M 14.33 -88 Q 33.65 -44 14.33 0 T 14.33 88"/><path d="M -88 14.33 Q -44 -4.99 0 14.33 T 88 14.33"/><path d="M 28.67 -88 Q 45.99 -44 28.67 0 T 28.67 88"/><path d="M -88 28.67 Q -44 11.350000000000001 0 28.67 T 88 28.67"/><path d="M 43.00 -88 Q 57.14 -44 43.00 0 T 43.00 88"/><path d="M -88 43.00 Q -44 28.86 0 43.00 T 88 43.00"/><path d="M 57.33 -88 Q 67.33 -44 57.33 0 T 57.33 88"/><path d="M -88 57.33 Q -44 47.33 0 57.33 T 88 57.33"/><path d="M 71.67 -88 Q 76.85 -44 71.67 0 T 71.67 88"/><path d="M -88 71.67 Q -44 66.49000000000001 0 71.67 T 88 71.67"/><path d="M 86.00 -88 Q 86 -44 86.00 0 T 86.00 88"/><path d="M -88 86.00 Q -44 86 0 86.00 T 88 86.00"/></g><path d="M -96 0 H 96 M 0 -96 V 96" stroke-dasharray="2 5" stroke-opacity=".45"/></svg>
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
              <svg viewBox="-128 -128 256 256" fill="none" stroke="currentColor" stroke-width=".65" stroke-opacity=".68" aria-hidden="true"><ellipse rx="64.00" ry="28.00" transform="translate(53.00 0.00) rotate(32.09)"/><ellipse rx="63.86" ry="29.17" transform="translate(52.92 2.52) rotate(38.51)"/><ellipse rx="63.44" ry="30.31" transform="translate(52.67 5.04) rotate(44.94)"/><ellipse rx="62.75" ry="31.39" transform="translate(52.25 7.54) rotate(51.37)"/><ellipse rx="61.82" ry="32.36" transform="translate(51.67 10.01) rotate(57.80)"/><ellipse rx="60.66" ry="33.22" transform="translate(50.93 12.46) rotate(64.23)"/><ellipse rx="59.32" ry="33.93" transform="translate(50.03 14.86) rotate(70.66)"/><ellipse rx="57.83" ry="34.47" transform="translate(48.97 17.22) rotate(77.09)"/><ellipse rx="56.23" ry="34.82" transform="translate(47.75 19.52) rotate(83.51)"/><ellipse rx="54.56" ry="34.99" transform="translate(46.39 21.77) rotate(89.94)"/><ellipse rx="52.88" ry="34.96" transform="translate(44.88 23.94) rotate(96.37)"/><ellipse rx="51.23" ry="34.73" transform="translate(43.22 26.04) rotate(102.80)"/><ellipse rx="49.66" ry="34.31" transform="translate(41.44 28.06) rotate(109.23)"/><ellipse rx="48.21" ry="33.71" transform="translate(39.52 29.99) rotate(115.66)"/><ellipse rx="46.93" ry="32.95" transform="translate(37.48 31.82) rotate(122.09)"/><ellipse rx="45.84" ry="32.05" transform="translate(35.32 33.55) rotate(128.51)"/><ellipse rx="44.99" ry="31.04" transform="translate(33.04 35.18) rotate(134.94)"/><ellipse rx="44.39" ry="29.94" transform="translate(30.67 36.70) rotate(141.37)"/><ellipse rx="44.06" ry="28.78" transform="translate(28.20 38.10) rotate(147.80)"/><ellipse rx="44.02" ry="27.61" transform="translate(25.64 39.39) rotate(154.23)"/><ellipse rx="44.25" ry="26.44" transform="translate(23.00 40.54) rotate(160.66)"/><ellipse rx="44.76" ry="25.32" transform="translate(20.28 41.57) rotate(167.09)"/><ellipse rx="45.53" ry="24.28" transform="translate(17.50 42.47) rotate(173.51)"/><ellipse rx="46.54" ry="23.34" transform="translate(14.67 43.24) rotate(179.94)"/><ellipse rx="47.77" ry="22.53" transform="translate(11.79 43.87) rotate(186.37)"/><ellipse rx="49.16" ry="21.87" transform="translate(8.88 44.36) rotate(192.80)"/><ellipse rx="50.70" ry="21.39" transform="translate(5.93 44.72) rotate(199.23)"/><ellipse rx="52.32" ry="21.10" transform="translate(2.97 44.93) rotate(205.66)"/><ellipse rx="54.00" ry="21.00" transform="translate(0.00 45.00) rotate(212.09)"/><ellipse rx="55.68" ry="21.10" transform="translate(-2.97 44.93) rotate(218.51)"/><ellipse rx="57.30" ry="21.39" transform="translate(-5.93 44.72) rotate(224.94)"/><ellipse rx="58.84" ry="21.87" transform="translate(-8.88 44.36) rotate(231.37)"/><ellipse rx="60.23" ry="22.53" transform="translate(-11.79 43.87) rotate(237.80)"/><ellipse rx="61.46" ry="23.34" transform="translate(-14.67 43.24) rotate(244.23)"/><ellipse rx="62.47" ry="24.28" transform="translate(-17.50 42.47) rotate(250.66)"/><ellipse rx="63.24" ry="25.32" transform="translate(-20.28 41.57) rotate(257.09)"/><ellipse rx="63.75" ry="26.44" transform="translate(-23.00 40.54) rotate(263.51)"/><ellipse rx="63.98" ry="27.61" transform="translate(-25.64 39.39) rotate(269.94)"/><ellipse rx="63.94" ry="28.78" transform="translate(-28.20 38.10) rotate(276.37)"/><ellipse rx="63.61" ry="29.94" transform="translate(-30.67 36.70) rotate(282.80)"/><ellipse rx="63.01" ry="31.04" transform="translate(-33.04 35.18) rotate(289.23)"/><ellipse rx="62.16" ry="32.05" transform="translate(-35.32 33.55) rotate(295.66)"/><ellipse rx="61.07" ry="32.95" transform="translate(-37.48 31.82) rotate(302.09)"/><ellipse rx="59.79" ry="33.71" transform="translate(-39.52 29.99) rotate(308.51)"/><ellipse rx="58.34" ry="34.31" transform="translate(-41.44 28.06) rotate(314.94)"/><ellipse rx="56.77" ry="34.73" transform="translate(-43.22 26.04) rotate(321.37)"/><ellipse rx="55.12" ry="34.96" transform="translate(-44.88 23.94) rotate(327.80)"/><ellipse rx="53.44" ry="34.99" transform="translate(-46.39 21.77) rotate(334.23)"/><ellipse rx="51.77" ry="34.82" transform="translate(-47.75 19.52) rotate(340.66)"/><ellipse rx="50.17" ry="34.47" transform="translate(-48.97 17.22) rotate(347.09)"/><ellipse rx="48.68" ry="33.93" transform="translate(-50.03 14.86) rotate(353.51)"/><ellipse rx="47.34" ry="33.22" transform="translate(-50.93 12.46) rotate(359.94)"/><ellipse rx="46.18" ry="32.36" transform="translate(-51.67 10.01) rotate(366.37)"/><ellipse rx="45.25" ry="31.39" transform="translate(-52.25 7.54) rotate(372.80)"/><ellipse rx="44.56" ry="30.31" transform="translate(-52.67 5.04) rotate(379.23)"/><ellipse rx="44.14" ry="29.17" transform="translate(-52.92 2.52) rotate(385.66)"/><ellipse rx="44.00" ry="28.00" transform="translate(-53.00 0.00) rotate(392.09)"/><ellipse rx="44.14" ry="26.83" transform="translate(-52.92 -2.52) rotate(398.51)"/><ellipse rx="44.56" ry="25.69" transform="translate(-52.67 -5.04) rotate(404.94)"/><ellipse rx="45.25" ry="24.61" transform="translate(-52.25 -7.54) rotate(411.37)"/><ellipse rx="46.18" ry="23.64" transform="translate(-51.67 -10.01) rotate(417.80)"/><ellipse rx="47.34" ry="22.78" transform="translate(-50.93 -12.46) rotate(424.23)"/><ellipse rx="48.68" ry="22.07" transform="translate(-50.03 -14.86) rotate(430.66)"/><ellipse rx="50.17" ry="21.53" transform="translate(-48.97 -17.22) rotate(437.09)"/><ellipse rx="51.77" ry="21.18" transform="translate(-47.75 -19.52) rotate(443.51)"/><ellipse rx="53.44" ry="21.01" transform="translate(-46.39 -21.77) rotate(449.94)"/><ellipse rx="55.12" ry="21.04" transform="translate(-44.88 -23.94) rotate(456.37)"/><ellipse rx="56.77" ry="21.27" transform="translate(-43.22 -26.04) rotate(462.80)"/><ellipse rx="58.34" ry="21.69" transform="translate(-41.44 -28.06) rotate(469.23)"/><ellipse rx="59.79" ry="22.29" transform="translate(-39.52 -29.99) rotate(475.66)"/><ellipse rx="61.07" ry="23.05" transform="translate(-37.48 -31.82) rotate(482.09)"/><ellipse rx="62.16" ry="23.95" transform="translate(-35.32 -33.55) rotate(488.51)"/><ellipse rx="63.01" ry="24.96" transform="translate(-33.04 -35.18) rotate(494.94)"/><ellipse rx="63.61" ry="26.06" transform="translate(-30.67 -36.70) rotate(501.37)"/><ellipse rx="63.94" ry="27.22" transform="translate(-28.20 -38.10) rotate(507.80)"/><ellipse rx="63.98" ry="28.39" transform="translate(-25.64 -39.39) rotate(514.23)"/><ellipse rx="63.75" ry="29.56" transform="translate(-23.00 -40.54) rotate(520.66)"/><ellipse rx="63.24" ry="30.68" transform="translate(-20.28 -41.57) rotate(527.09)"/><ellipse rx="62.47" ry="31.72" transform="translate(-17.50 -42.47) rotate(533.51)"/><ellipse rx="61.46" ry="32.66" transform="translate(-14.67 -43.24) rotate(539.94)"/><ellipse rx="60.23" ry="33.47" transform="translate(-11.79 -43.87) rotate(546.37)"/><ellipse rx="58.84" ry="34.13" transform="translate(-8.88 -44.36) rotate(552.80)"/><ellipse rx="57.30" ry="34.61" transform="translate(-5.93 -44.72) rotate(559.23)"/><ellipse rx="55.68" ry="34.90" transform="translate(-2.97 -44.93) rotate(565.66)"/><ellipse rx="54.00" ry="35.00" transform="translate(-0.00 -45.00) rotate(572.09)"/><ellipse rx="52.32" ry="34.90" transform="translate(2.97 -44.93) rotate(578.51)"/><ellipse rx="50.70" ry="34.61" transform="translate(5.93 -44.72) rotate(584.94)"/><ellipse rx="49.16" ry="34.13" transform="translate(8.88 -44.36) rotate(591.37)"/><ellipse rx="47.77" ry="33.47" transform="translate(11.79 -43.87) rotate(597.80)"/><ellipse rx="46.54" ry="32.66" transform="translate(14.67 -43.24) rotate(604.23)"/><ellipse rx="45.53" ry="31.72" transform="translate(17.50 -42.47) rotate(610.66)"/><ellipse rx="44.76" ry="30.68" transform="translate(20.28 -41.57) rotate(617.09)"/><ellipse rx="44.25" ry="29.56" transform="translate(23.00 -40.54) rotate(623.51)"/><ellipse rx="44.02" ry="28.39" transform="translate(25.64 -39.39) rotate(629.94)"/><ellipse rx="44.06" ry="27.22" transform="translate(28.20 -38.10) rotate(636.37)"/><ellipse rx="44.39" ry="26.06" transform="translate(30.67 -36.70) rotate(642.80)"/><ellipse rx="44.99" ry="24.96" transform="translate(33.04 -35.18) rotate(649.23)"/><ellipse rx="45.84" ry="23.95" transform="translate(35.32 -33.55) rotate(655.66)"/><ellipse rx="46.93" ry="23.05" transform="translate(37.48 -31.82) rotate(662.09)"/><ellipse rx="48.21" ry="22.29" transform="translate(39.52 -29.99) rotate(668.51)"/><ellipse rx="49.66" ry="21.69" transform="translate(41.44 -28.06) rotate(674.94)"/><ellipse rx="51.23" ry="21.27" transform="translate(43.22 -26.04) rotate(681.37)"/><ellipse rx="52.88" ry="21.04" transform="translate(44.88 -23.94) rotate(687.80)"/><ellipse rx="54.56" ry="21.01" transform="translate(46.39 -21.77) rotate(694.23)"/><ellipse rx="56.23" ry="21.18" transform="translate(47.75 -19.52) rotate(700.66)"/><ellipse rx="57.83" ry="21.53" transform="translate(48.97 -17.22) rotate(707.09)"/><ellipse rx="59.32" ry="22.07" transform="translate(50.03 -14.86) rotate(713.51)"/><ellipse rx="60.66" ry="22.78" transform="translate(50.93 -12.46) rotate(719.94)"/><ellipse rx="61.82" ry="23.64" transform="translate(51.67 -10.01) rotate(726.37)"/><ellipse rx="62.75" ry="24.61" transform="translate(52.25 -7.54) rotate(732.80)"/><ellipse rx="63.44" ry="25.69" transform="translate(52.67 -5.04) rotate(739.23)"/><ellipse rx="63.86" ry="26.83" transform="translate(52.92 -2.52) rotate(745.66)"/></svg>
              <div class="series-name">Boolean Complexity<br>Rigidity</div>
            </div>
            <div class="volume-text">
              <h3>The Space Cost of One-Pass Circuit Recognition</h3>
              <div class="volume-meta"><span>Vol. II &nbsp;·&nbsp; 14 pages</span><span class="read-volume">Read PDF <span aria-hidden="true">↗</span></span></div>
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
        <p>We have set this route aside for now. To revive it, we would need an argument that defeats all the allowed recovery procedures on a common instance at arbitrarily large scales. A failure at one finite size cannot establish that.</p>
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
