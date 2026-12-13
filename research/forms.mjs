import { formNavigation } from './edition.mjs';
export const forms = [
  {
    id: 'hopf', name: 'Hopf fibration',
    description: 'Start with all the points one unit from the origin in four dimensions. Together they form the 3-sphere. The Hopf fibration divides it into circles, one through each point. Every pair of circles links exactly once. Each thread you see here traces one of those circles.'
  },
  {
    id: '24-cell', name: 'The 24-cell',
    description: 'The 24-cell is a four-dimensional shape bounded by 24 regular octahedra. Its 96 edges are all the same length. From one angle, its vertices line up in two perfect rings of twelve. As the shape turns, the rings come apart and you can trace the connections between them.'
  },
  {
    id: 'veronese', name: 'Veronese surface',
    description: 'Picture a sphere with each point identified with the point directly opposite it. The resulting space is the real projective plane. The Veronese surface places it in five dimensions without self-intersections. As the view turns, distinct parts of the surface appear to pass through one another in projection.'
  },
  {
    id: 'klein-bottle', name: 'Klein bottle',
    description: 'Join the ends of a cylinder after reversing one of its circular rims. The result has a single side and no boundary. In three dimensions the tube appears to pass through itself. A fourth coordinate gives the two sheets room to pass without touching.'
  },
  {
    id: 'trefoil', name: 'Trefoil in the 3-sphere',
    description: 'In four dimensions, pair a point circling twice in one plane with a point circling three times in a perpendicular plane. Together they trace a trefoil knot on the 3-sphere. The band follows nearby paths so you can see the turns as they pass in front of one another.'
  },
  {
    id: 'complex-parabola', name: 'Complex parabola',
    description: 'Squaring a complex number doubles its angle and squares its distance from zero. The input and output each need two coordinates, so their graph lives in four dimensions. Trace a ring of inputs around the origin once and its image winds around twice.'
  },
  {
    id: 'exponential', name: 'Complex exponential',
    description: 'A complex input takes two coordinates, and so does its exponential. This four-dimensional graph shows a strip of inputs. Moving along one direction changes the size of the output. Moving along the other turns it in a circle, bringing it back to the same value every full turn.'
  },
  {
    id: 'tesseract', name: 'Tesseract',
    description: 'Move a square perpendicular to its plane and its path fills a cube. Move that cube in a fourth perpendicular direction and its path fills a tesseract. Eight cubes form its boundary. The figure traces the 32 edges that join its 16 corners.'
  },
  {
    id: '16-cell', name: 'The 16-cell',
    description: 'Take one step in both directions along each of four perpendicular axes. Those eight points are the vertices of the 16-cell. Join every pair except the four opposite pairs. The resulting 24 edges outline sixteen regular tetrahedra, the cells of this four-dimensional shape.'
  },
  {
    id: 'duoprism', name: '5–6 duoprism',
    description: 'Pair each corner of a pentagon with each corner of a hexagon in a perpendicular plane. The 30 pairs become vertices in four dimensions. Follow one set of edges and you find six pentagons. Follow the other and you find five hexagons, with every vertex shared between the two families.'
  },
  {
    id: 'mobius', name: 'Möbius band',
    description: 'A strip joined after half a turn has just one side. Here its width swings through a fourth coordinate as the strip bends around its center. Start on either edge and follow it. You have to travel twice around the center before you return to the same point.'
  },
  {
    id: 'whitney', name: 'Whitney sphere',
    description: 'Take a point on a sphere and record its two horizontal coordinates. Then record those same coordinates multiplied by its height. These four numbers distinguish every point except the two poles, which meet at the origin. That single crossing belongs to the surface itself, even in four dimensions.'
  },
  {
    id: 'lawson', name: 'Lawson surface',
    description: 'Two circles turn at different speeds in perpendicular planes. At each instant a great circle on the 3-sphere passes through the two moving points. With one point turning three times as fast as the other, the sweep traces the Lawson surface shown here, a minimal surface in the 3-sphere.'
  },
  {
    id: 'fermat', name: 'Fermat quartic',
    description: 'Which pairs of complex numbers have fourth powers that add up to one? Each number has two real coordinates, so the pairs form a surface in four dimensions. This view shows a bounded portion of it. The separate sheets come from the different choices of complex roots.'
  },
  {
    id: 'complex-hyperbola', name: 'Complex hyperbola',
    description: 'Choose a nonzero complex number and pair it with its reciprocal. The pair occupies four real coordinates. As the first number turns, the second turns the other way. As one grows, the other shrinks. The narrow waist marks the circle where both numbers have magnitude one.'
  }
];

const arrow = '<svg viewBox="0 0 24 24" width="20" height="20" fill="none" stroke="currentColor" stroke-width="1.4" aria-hidden="true"><path d="M3 12h18m-7-7 7 7-7 7"/></svg>';
export function artwork(form, hero = false) {
  const label = 'Learn about ' + form.name;
  const img = `<noscript><img class="form-still" src="forms/${form.id}-dark.webp" width="1080" height="900" alt=""></noscript><canvas aria-hidden="true" hidden></canvas>`;
  if (!hero) return `<figure class="math-form" data-form="${form.id}" aria-label="${form.name}">${img}</figure>`;
  return `<div class="form-study">
    <a class="math-form" data-form="${form.id}" href="${form.id}.html" aria-label="${label}">${img}</a>
  </div>`;
}

export function detail(form) {
  return `<main id="main" class="shell form-detail">
    ${artwork(form)}
    <article>
      <h1>${form.name}</h1>
      <p>${form.description}</p>
      ${formNavigation(form, forms)}
      <a class="form-return" href="./?shape=${form.id}">${arrow}Back to Plenum Research</a>
    </article>
  </main>`;
}
