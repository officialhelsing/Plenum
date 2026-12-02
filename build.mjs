import fs from 'node:fs';
import { orbitArtwork } from './orbit-shape.mjs';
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

const homeFile = path.join(root, 'index.html');
const home = fs.readFileSync(homeFile, 'utf8');
const orbitSlot = /<!-- orbit:start -->[\s\S]*?<!-- orbit:end -->/;
if (!orbitSlot.test(home)) throw Error('Missing homepage orbit slot.');
fs.writeFileSync(homeFile, home.replace(orbitSlot, () => '<!-- orbit:start -->' + orbitArtwork() + '<!-- orbit:end -->'));
