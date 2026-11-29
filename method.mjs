// Each plate is an editorial drawing of an activity, independent of the catalogue.
const stages = [
  {
    id: 'explore', label: 'Explore',
    description: 'Start with an open question and develop several explanations worth testing.',
    curves(u) {
      return [
        [33,187+2*u], [135,187], [171+15*u,181-141*u], [259+60*u,171-131*u],
        [343+45*u,161-121*u], [411-40*u,205+109*u], [542-27*u,202+88*u]
      ];
    }
  },
  {
    id: 'test', label: 'Test',
    description: 'Look for a case that breaks the argument. Use the exception to revise its assumptions.',
    curves(u) {
      return [
        [32,238-7*u], [164,238-9*u], [207-39*u,110+6*u], [319-42*u,78+44*u],
        [463+55*u,38+41*u], [451-68*u,253+6*u], [306-41*u,248-29*u],
        [180-7*u,244-33*u], [317+69*u,94-35*u], [534,128-7*u]
      ];
    }
  },
  {
    id: 'verify', label: 'Verify',
    description: 'Set out what the result covers and give readers the proof or computation to check it.',
    curves(u) {
      return [
        [35+12*u,42+235*u], [147-29*u,36+249*u], [166+37*u,87+80*u], [265+11*u,134+52*u],
        [344-15*u,178+42*u], [417+16*u,188-11*u], [536,188]
      ];
    }
  }
];

function plate(stage) {
  const paths = [];
  const strands = 50;
  for (let i = 0; i < strands; i++) {
    const u = i / (strands-1);
    const [start, ...controls] = stage.curves(u);
    const point = ([x,y]) => x.toFixed(1)+' '+y.toFixed(1);
    const d = 'M'+point(start)+' C'+controls.map(point).join(' ');
    paths.push(`<path d="${d}" pathLength="1"/>`);
  }
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 580 320" class="method-plate stage-${stage.id}" aria-hidden="true" focusable="false"><g fill="none" stroke="#242524" stroke-width="1.45" stroke-linecap="round">${paths.join('')}</g></svg>`;
}

export function researchMethod() {
  const choices = stages.map(({id,label},index)=>`<input class="method-radio" type="radio" id="method-${id}" name="method" aria-describedby="note-${id}"${index===0?' checked':''}><label for="method-${id}">${label}</label>`).join('');
  const notes = stages.map(({id,description})=>`<p class="stage-${id}" id="note-${id}">${description}</p>`).join('');
  return `<fieldset class="research-method">
    <legend class="visually-hidden">How we research</legend>
    ${choices}
    <div class="method-art" aria-hidden="true">${stages.map(plate).join('')}</div>
    <div class="method-notes">${notes}</div>
  </fieldset>`;
}
