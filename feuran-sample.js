import { makeField } from './feuran-field.js';
const points = makeField();
self.postMessage(points, [points.buffer]);
self.close();
