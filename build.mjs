import fs from 'node:fs';
import { orbitArtwork } from './orbit-shape.mjs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const root = path.dirname(fileURLToPath(import.meta.url));
const feeds = [
  ['Research', 'https://officialhelsing.github.io/PlenumResearch/'],
  ['Cyber', 'https://officialhelsing.github.io/PlenumCyber/']
];
function esc(value) {
  return String(value).replace(/[&<>"']/g, c => ({'&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;'}[c]));
}
function formatEntry(row, area, base) {
  if (row.area !== area || !row.id || !row.title || !row.url || !row.summary) throw Error('Invalid catalogue entry');
  function link(relative) {
    const url = new URL(relative,base);
    if (!url.href.startsWith(base)) throw Error('URL outside product site: ' + url.href);
    return url.href;
  }
  return { ...row, url: link(row.url), ...(row.artifacts ? {artifacts:row.artifacts.map(a=>({...a,url:link(a.url)}))} : {}) };
}
const args = process.argv.slice(2);
let catalogue;
if (!args.length) {
  catalogue = JSON.parse(fs.readFileSync(path.join(root,'technology.json'),'utf8'));
} else {
  const local = args[0] === '--local' && args.length === 3;
  if (!local && !(args.length === 1 && args[0] === '--refresh')) throw Error('Use --refresh or --local <research-feed> <cyber-feed>.');
  const entries = [];
  for (const [index,[area,base]] of feeds.entries()) {
    let text;
    if (local) text = fs.readFileSync(args[index+1],'utf8');
    else {
      const response = await fetch(base + 'entries.json');
      if (!response.ok) throw Error('Cannot read ' + area + ' feed: ' + response.status);
      text = await response.text();
    }
    const feed = JSON.parse(text);
    if (feed.schemaVersion !== 1 || !Array.isArray(feed.entries)) throw Error('Unknown product feed.');
    entries.push(...feed.entries.map(row=>formatEntry(row,area,base)));
  }
  if (new Set(entries.map(r=>r.id)).size !== entries.length) throw Error('Duplicate entry ID');
  entries.sort((a,b)=>Number(b.kind==='Tool') - Number(a.kind==='Tool'));
  catalogue = {schemaVersion:1,entries};
}
const rows = catalogue.entries.map(row=>`<li class="asset-row" data-area="${esc(row.area)}" data-kind="${esc(row.kind)}"><span class="asset-type">${esc(row.kind)}</span><div><a href="${esc(row.url)}">${esc(row.title)}</a><p>${esc(row.summary)}</p></div><span class="asset-area">${esc(row.area)}</span></li>`).join('\n');
const template = fs.readFileSync(path.join(root,'library.template'),'utf8');
const html = template.replace('{{COUNT}}',String(catalogue.entries.length)).replace('{{ROWS}}',()=>rows);
fs.writeFileSync(path.join(root,'technology.html'),html);
fs.writeFileSync(path.join(root,'technology.json'),JSON.stringify(catalogue,null,2)+'\n');
console.log('Built directory with '+catalogue.entries.length+' entries.');

const homeFile = path.join(root, 'index.html');
const home = fs.readFileSync(homeFile, 'utf8');
const orbitSlot = /<!-- orbit:start -->[\s\S]*?<!-- orbit:end -->/;
if (!orbitSlot.test(home)) throw Error('Missing homepage orbit slot.');
fs.writeFileSync(homeFile, home.replace(orbitSlot, () => '<!-- orbit:start -->' + orbitArtwork() + '<!-- orbit:end -->'));
