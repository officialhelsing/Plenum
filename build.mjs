import fs from 'node:fs';
import { navigationHead } from './navigation-head.mjs';
import { orbitArtwork } from './orbit-shape.mjs';
import { masthead } from './masthead.mjs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const root = path.dirname(fileURLToPath(import.meta.url));
// Research validates the papers and calculates the artifact hashes during this build.
await import('./research/build.mjs');
const researchBase = 'https://officialhelsing.github.io/Plenum/research/';
const feed = JSON.parse(fs.readFileSync(path.join(root, 'research', 'entries.json'), 'utf8'));
function researchLink(relative) {
  const url = new URL(relative, researchBase);
  if (!url.href.startsWith(researchBase)) throw Error('Resource outside Research: ' + url.href);
  return url.href;
}
const catalogue = { ...feed, entries: feed.entries.map(row => ({
  ...row, url: researchLink(row.url),
  ...(row.artifacts ? {artifacts: row.artifacts.map(a => ({...a, url: researchLink(a.url)}))} : {})
})) };
fs.writeFileSync(path.join(root,'technology.json'),JSON.stringify(catalogue,null,2)+'\n');
console.log('Indexed '+catalogue.entries.length+' publications.');

function fillSlot(html, name, content) {
  const start = '<!-- ' + name + ':start -->';
  const end = '<!-- ' + name + ':end -->';
  const from = html.indexOf(start), to = html.indexOf(end);
  if (from < 0 || to < from || html.lastIndexOf(start) !== from || html.lastIndexOf(end) !== to) {
    throw Error('Missing or ambiguous HTML slot: ' + name);
  }
  return html.slice(0, from + start.length) + '\n' + content + '\n' + html.slice(to);
}

for (const file of ['index.html', 'clifford-torus.html', 'feuran.html']) {
  const fullPath = path.join(root, file);
  let html = fillSlot(fs.readFileSync(fullPath, 'utf8'), 'masthead', masthead(file));
  html = fillSlot(html, 'motion', navigationHead('./'));
  if (file === 'clifford-torus.html') {
    html = fillSlot(html, 'orbit', orbitArtwork());
  }
  fs.writeFileSync(fullPath, html);
}

for (const route of ['lab/index.html','lab/open-problems.html','lab/kash.html','lab/perfect.html']) {
  const labFile=path.join(root,route);
  fs.writeFileSync(labFile,fillSlot(fs.readFileSync(labFile,"utf8"),"masthead",masthead(route)));
}
