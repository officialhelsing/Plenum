// Project the cross-sections of a bent torus into the hero's SVG viewBox.
const rings = 68;
const tau = 2 * Math.PI;
const tilt = .95;
const bank = -.29;
const unit = vector => {
  const length = Math.hypot(...vector);
  return vector.map(v => v / length);
};
const cross = (a, b) => [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]];

function project([x,y,z]) {
  const vertical = y*Math.cos(tilt) - z*Math.sin(tilt);
  return [x*Math.cos(bank) - vertical*Math.sin(bank), x*Math.sin(bank) + vertical*Math.cos(bank), y*Math.sin(tilt) + z*Math.cos(tilt)];
}

export function ringGeometry(phase) {
  return Array.from({length:rings}, (_, i) => {
    const u = tau*i/rings;
    const bend = 2*u - phase;
    const radius = 131 + 16*Math.sin(bend);
    const dr = 32*Math.cos(bend);
    const z = 42*Math.sin(bend + .64);
    const center = project([radius*Math.cos(u), radius*Math.sin(u), z]);
    const tangent = unit([dr*Math.cos(u)-radius*Math.sin(u), dr*Math.sin(u)+radius*Math.cos(u), 84*Math.cos(bend+.64)]);
    const radial = unit(cross(tangent,[0,0,1]));
    const normal = cross(radial,tangent);
    const twist = .72*Math.sin(u+phase) + .46;
    const width = 38 + 7*Math.cos(3*u+phase);
    const a = project(radial.map((v,k) => width*(v*Math.cos(twist) + normal[k]*Math.sin(twist))));
    const b = project(normal.map((v,k) => 54*(v*Math.cos(twist) - radial[k]*Math.sin(twist))));
    const matrix = [a[0],a[1],b[0],b[1],214+center[0],155+center[1]];
    return {
      transform: 'matrix('+matrix.map(v=>v.toFixed(3)).join(' ')+')',
      opacity: (.55 + .40*center[2]/175).toFixed(3)
    };
  });
}

export function orbitArtwork() {
  const paths = ringGeometry(0).map(r =>
    `<circle r="1" vector-effect="non-scaling-stroke" transform="${r.transform}" opacity="${r.opacity}"/>`);
  return `<svg class="orbit-art" viewBox="0 -22 428 346" width="428" height="346" aria-hidden="true" focusable="false">
  <g fill="none" stroke="currentColor" stroke-width="1.05">${paths.join('\n')}</g></svg>`;
}
