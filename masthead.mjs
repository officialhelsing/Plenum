import {posix as path} from 'node:path';
const routes=[['Research','research/index.html'],['P vs NP','research/p-vs-np.html'],['Lab','lab/index.html']];
const angel="<svg aria-hidden=\"true\" width=\"24\" height=\"22\" viewBox=\"0 0 28 24\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.55\" stroke-linecap=\"round\" stroke-linejoin=\"round\">\n      <ellipse cx=\"14\" cy=\"5\" rx=\"4\" ry=\"1.65\"/>\n      <path d=\"M13.9 19C13 11 8 12 1.8 7.2c.6 4 2.4 7 6.7 8.3M5 14c1.2 3.8 4 5.6 7 6.2\"/>\n      <path d=\"M14.1 19C15 11 20 12 26.2 7.2c-.6 4-2.4 7-6.7 8.3M23 14c-1.2 3.8-4 5.6-7 6.2\"/>\n    </svg>";
export function masthead(page) {
  const directory=path.dirname(page);
  const href=target=>path.relative(directory,target).replace(/(^|\/)index\.html$/,'$1')||'./';
  const pnp=page==='research/p-vs-np.html',lab=page==='lab/index.html',research=page.startsWith('research/');
  const suffix=pnp?'P vs NP':lab?'Lab':research?'Research':'';
  const section=pnp?routes[1][1]:lab?routes[2][1]:routes[0][1];
  const brand='<a class="brand" href="'+href('index.html')+'" aria-label="Plenum home"><span class="brand-word">Plenum</span></a>';
  const division=suffix?'<a class="division-name" href="'+href(section)+'">'+suffix+'</a>':'';
  const links=routes.map(([label,target])=>'<a href="'+href(target)+'"'+(target===page?' aria-current="page"':'')+'>'+label+'</a>').join('');
  const toggle='<button class="fleet-angel" type="button" data-home-theme aria-label="Light mode" aria-pressed="false" title="Switch to light mode" disabled>'+angel+'</button>';
  const flight=page==='feuran.html'?'<button class="wing-toggle feuran-flight-action" type="button" aria-label="Let FEURAN fly" aria-haspopup="dialog" disabled>'+angel+'</button>':'';
  const theme=page==='index.html'?'':'<script src="'+href('home-theme.js')+'?v=fleet-1"></script>';
  return '<header class="mast"><div class="identity">'+brand+division+'</div><nav class="fleet-navigation" aria-label="Main navigation">'+links+toggle+'</nav></header>'+theme+flight;
}
