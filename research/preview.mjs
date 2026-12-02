import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.dirname(fileURLToPath(import.meta.url));
const records = JSON.parse(fs.readFileSync(path.join(root,'catalogue.json'),'utf8'));
const paths = new Set(['index.html','entries.json','technology.html','technology.json','openapi.json','woven-alloy-share.jpg','trust-stack-share.jpg','filters.html','platform.css','platform.js','woven-alloy.webp','trust-stack.webp','about.html','research.html','cyber.html','papers.html','journal.css','journal.js','starfield.js','plenum-mark.svg','plenum-lockup.svg','plenum-preview-v1.jpg','plenum-icon.png','catalogue.json']);
const supplement=JSON.parse(fs.readFileSync(path.join(root,'cofactor-supplement.json'),'utf8'));
for (const row of [...records,supplement]) {
  paths.add('paper-'+row.id+'.html');
  if (row.figure) paths.add(row.figure.image);
  paths.add(row.pdf);
  if (row.archivePdf) paths.add(row.archivePdf);
  for (const name of row.files) paths.add('proofs/'+row.id+'/'+name);
}
const types = {'.html':'text/html; charset=utf-8','.css':'text/css','.js':'text/javascript','.json':'application/json','.pdf':'application/pdf','.lean':'text/plain; charset=utf-8','.zip':'application/zip','.svg':'image/svg+xml','.webp':'image/webp','.png':'image/png','.jpg':'image/jpeg'};
const port = Number(process.argv[2] || 4817);
http.createServer((request,response)=>{
  let file;
  try { file=decodeURIComponent(new URL(request.url,'http://localhost').pathname).slice(1) || 'index.html'; }
  catch { response.writeHead(400).end(); return; }
  if (request.method !== 'GET' && request.method !== 'HEAD') { response.writeHead(405,{Allow:'GET, HEAD'}).end(); return; }
  if (!paths.has(file)) { response.writeHead(404).end(); return; }
  const target=path.join(root,file);
  fs.stat(target,(error,info)=>{
    if (error || !info.isFile()) { response.writeHead(404).end(); return; }
    response.writeHead(200,{'Content-Type':types[path.extname(file)] || 'application/octet-stream','Content-Length':info.size,'Cache-Control':'no-store'});
    if (request.method==='HEAD') response.end();
    else fs.createReadStream(target).on('error',()=>response.destroy()).pipe(response);
  });
}).listen(port,'127.0.0.1',()=>console.log('Plenum preview at http://127.0.0.1:'+port+'/'));
