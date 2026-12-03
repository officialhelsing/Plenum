import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.dirname(fileURLToPath(import.meta.url));
const parent = path.dirname(root);
const base = '/Plenum/';
const company = new Set(['index.html', 'about.html', 'technology.html', 'technology.json', 'site.css', 'masthead.css',
  'theme.js', 'starfield.js', 'orbit.js', 'orbit-shape.mjs', 'plenum-fold-dark.webp', 'plenum-fold-light.webp',
  'plenum-lockup.svg', 'plenum-mark.svg', 'plenum-icon.png']);
const records = JSON.parse(fs.readFileSync(path.join(root,'catalogue.json'),'utf8'));
const paths = new Set(['index.html','entries.json','technology.html','filters.html','about.html','research.html','papers.html','journal.css','journal.js','starfield.js','plenum-mark.svg','plenum-lockup.svg','plenum-preview-v1.jpg','plenum-icon.png','catalogue.json']);
paths.add('starfield-still.png');
for (const {paper} of JSON.parse(fs.readFileSync(path.join(root, 'findings.json'), 'utf8'))) {
  paths.add('findings/' + paper + '.webp');
}
const supplement=JSON.parse(fs.readFileSync(path.join(root,'cofactor-supplement.json'),'utf8'));
for (const file of ['frontier.html', 'frontier.js', 'frontier-portrait.png']) paths.add(file);
for (const row of [...records,supplement]) {
  paths.add('paper-'+row.id+'.html');
  if (row.figure) paths.add(row.figure.image);
  paths.add(row.pdf);
  for (const name of row.files) paths.add('proofs/'+row.id+'/'+name);
}
const types = {'.html':'text/html; charset=utf-8','.css':'text/css','.js':'text/javascript','.mjs':'text/javascript','.json':'application/json','.pdf':'application/pdf','.lean':'text/plain; charset=utf-8','.zip':'application/zip','.svg':'image/svg+xml','.webp':'image/webp','.png':'image/png','.jpg':'image/jpeg'};
const port = Number(process.argv[2] || 4817);
function researchFile(name) {
  return paths.has(name) || /^papers\/[A-Za-z0-9_-]+\.pdf$/.test(name);
}
http.createServer((request,response)=>{
  let pathname, search;
  try {
    const url = new URL(request.url, 'http://localhost');
    pathname = decodeURIComponent(url.pathname);
    search = url.search;
  }
  catch { response.writeHead(400).end(); return; }
  if (request.method !== 'GET' && request.method !== 'HEAD') { response.writeHead(405,{Allow:'GET, HEAD'}).end(); return; }
  if (pathname === '/Plenum' || pathname === base + 'research') {
    response.writeHead(302, {Location: pathname + '/' + search}).end();
    return;
  }
  if (!pathname.startsWith(base)) {
    const legacy = pathname.slice(1) || 'index.html';
    if (!researchFile(legacy)) { response.writeHead(404).end(); return; }
    response.writeHead(302, {Location: base + 'research/' + (legacy === 'index.html' ? '' : legacy) + search}).end();
    return;
  }
  let file = pathname.slice(base.length);
  if (!file || file.endsWith('/')) file += 'index.html';
  const allowed = file.startsWith('research/') ? researchFile(file.slice('research/'.length)) : company.has(file);
  if (!allowed) { response.writeHead(404).end(); return; }
  const target = path.join(parent, file);
  fs.stat(target,(error,info)=>{
    if (error || !info.isFile()) { response.writeHead(404).end(); return; }
    response.writeHead(200,{'Content-Type':types[path.extname(file)] || 'application/octet-stream','Content-Length':info.size,'Cache-Control':'no-store'});
    if (request.method==='HEAD') response.end();
    else fs.createReadStream(target).on('error',()=>response.destroy()).pipe(response);
  });
}).listen(port,'127.0.0.1',()=>console.log('Plenum preview at http://127.0.0.1:'+port+'/'));
