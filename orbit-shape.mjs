// The first arc is the one in plenum-mark.svg. The other three are quarter turns.
const arcCenter = [22.4009899648, 13.6011726729];
const start = -1.67559365795;
const sweep = 3.98029458647;
const radius = 8.9;
const sectionRadius = 1.26;
const tau = 2 * Math.PI;

export function orbitArtwork() {
  const paths = [0,90,180,270].map(turn => `<path d="M21.47 4.75 A8.9 8.9 0 1 1 16.44 20.21" transform="rotate(${turn} 18 18)"/>`);
  return `<svg class="orbit-art" viewBox="-3 -3 42 42" width="420" height="420" aria-hidden="true" focusable="false"><g fill="none" stroke="currentColor" stroke-width="2.15" stroke-linecap="round">${paths.join('')}</g></svg><canvas class="knot-scene" aria-hidden="true" hidden></canvas>`;
}

export function knotMesh() {
  const vertices = [], indices = [];
  const lengthSteps = 108, sides = 60, capSteps = 10;
  for (let turn=0; turn<4; turn++) {
    const rot = turn * Math.PI / 2;
    const rotate = (x,y,z) => [x*Math.cos(rot)-y*Math.sin(rot), -(x*Math.sin(rot)+y*Math.cos(rot)), z];
    const first = vertices.length / 8;
    const rows = lengthSteps + 2*capSteps;
    for (let row = 0; row<=rows; row++) {
      const u = Math.max(0, Math.min(1, (row-capSteps)/lengthSteps));
      const theta = start + sweep*u;
      const cap = row<capSteps ? (row/capSteps-1)*Math.PI/2 : row>capSteps+lengthSteps ? (row-capSteps-lengthSteps)/capSteps*Math.PI/2 : 0;
      const dz = 1.50*tau*Math.cos(tau*u-.55)/(radius*sweep);
      const norm = Math.hypot(1,dz);
      const tx = -Math.sin(theta)/norm, ty = Math.cos(theta)/norm, tz = dz/norm;
      const rx = Math.cos(theta), ry = Math.sin(theta);
      const bx = -tz*ry, by = tz*rx, bz = -1/norm;
      const cx = arcCenter[0]-18+radius*rx, cy = arcCenter[1]-18+radius*ry;
      const cz = 1.50*Math.sin(tau*u-.55);
      for (let j=0; j<=sides; j++) {
        const v = tau*j/sides;
        const a = Math.cos(cap)*Math.cos(v), b = Math.cos(cap)*Math.sin(v), c = Math.sin(cap);
        const nx = rx*a+bx*b+tx*c, ny = ry*a+by*b+ty*c, nz = bz*b+tz*c;
        vertices.push(...rotate(cx+sectionRadius*nx,cy+sectionRadius*ny,cz+sectionRadius*nz),...rotate(nx,ny,nz),u,j/sides);
        if (row && j) {
          const k=first+row*(sides+1)+j;
          indices.push(k-sides-2,k-1,k,k-sides-2,k,k-sides-1);
        }
      }
    }
  }
  return {vertices:new Float32Array(vertices),indices:new Uint16Array(indices)};
}
