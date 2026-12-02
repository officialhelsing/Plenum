// Parameter grid for the four swept sheets. The shader evaluates each sheet in 3D.
export function knotMesh() {
  const steps = 176, strips = 32;
  const vertices = [], indices = [];
  for (let arc = 0; arc < 4; arc++) {
    const first = vertices.length / 3;
    for (let i = 0; i <= steps; i++) {
      for (let j = 0; j <= strips; j++) {
        vertices.push(i / steps, j / strips, arc);
        if (i && j) {
          const k = first + i * (strips + 1) + j;
          indices.push(k - strips - 2, k - 1, k, k - strips - 2, k, k - strips - 1);
        }
      }
    }
  }
  return {vertices: new Float32Array(vertices), indices: new Uint16Array(indices)};
}

export function orbitArtwork() {
  return '<span class="orbit-art" aria-hidden="true"></span><canvas class="knot-scene" aria-hidden="true" hidden></canvas>';
}
