// Matching cubic segments let the same ink line pass continuously through each pose.
function wave(u) {
  return [
    [28,185+4*u], [94,185], [139,186-40*u], [194+18*u,155-70*u],
    [251+24*u,123-96*u], [303+45*u,107-90*u], [343+37*u,130-55*u],
    [415+11*u,170+22*u], [455-29*u,224+102*u], [547-17*u,198+62*u]
  ];
}

function fold(u) {
  return [
    [31,224-6*u], [142,223-8*u], [209-36*u,97+5*u], [318-37*u,75+43*u],
    [466+44*u,44+36*u], [453-61*u,257+7*u], [305-38*u,245-28*u],
    [163-12*u,235-33*u], [327+65*u,90-28*u], [542,123-7*u]
  ];
}

function fan(u) {
  return [
    [35+13*u,64+187*u], [103-13*u,61+196*u], [156+8*u,88+125*u], [220+11*u,109+79*u],
    [286+10*u,132+36*u], [321+9*u,144+22*u], [364+6*u,152+14*u],
    [420+8*u,162+6*u], [470,170-2*u], [543,169]
  ];
}

function pathData(points) {
  const [start,...controls] = points.map(pair => pair.map(n => n.toFixed(1)).join(' '));
  return 'M'+start+' C'+controls.join(' ');
}

export function ribbonArtwork() {
  const strands = 44;
  const paths = Array.from({length:strands}, (_,i) => {
    const u = i/(strands-1);
    const [a,b,c] = [wave,fold,fan].map(pose => pathData(pose(u)));
    return `<path d="${a}"><animate attributeName="d" begin="indefinite" dur="24s" repeatCount="indefinite" calcMode="spline" keyTimes="0;0.38;0.67;1" keySplines=".42 0 .58 1;.42 0 .58 1;.42 0 .58 1" values="${a};${b};${c};${a}"/></path>`;
  });
  return `<div class="ribbon" aria-hidden="true"><svg viewBox="0 0 580 320" width="580" height="320" focusable="false"><g fill="none" stroke="currentColor" stroke-width="1.2" stroke-linecap="round">${paths.join('')}</g></svg></div>`;
}
