import fs from 'node:fs';
import { navigationHead } from './navigation-head.mjs';
import { orbitArtwork } from './orbit-shape.mjs';
import { companyMenu } from './masthead.mjs';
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
  const body = html.slice(from + start.length, to);
  const next = typeof content === 'function' ? content(body) : '\n' + content + '\n';
  return html.slice(0, from + start.length) + next + html.slice(to);
}

// Only pages with a shared masthead belong here. Lab redirects have no header.
for (const file of ['index.html', 'clifford-torus.html', 'feuran.html', 'lab/index.html', 'lab/kash.html']) {
  const fullPath = path.join(root, file);
  // Keep each page's own identity, artwork and controls around the menu.
  let html = fillSlot(fs.readFileSync(fullPath, 'utf8'), 'masthead', header => {
    const menu = /<details class="company-nav">[\s\S]*?<\/details>/g;
    if (header.match(menu)?.length !== 1) throw Error('Expected one company menu in ' + file);
    return header.replace(menu, () => companyMenu(file));
  });
  if (!file.startsWith('lab/')) html = fillSlot(html, 'motion', navigationHead('./'));
  if (file === 'clifford-torus.html') {
    html = fillSlot(html, 'orbit', orbitArtwork());
  }
  fs.writeFileSync(fullPath, html);
}
