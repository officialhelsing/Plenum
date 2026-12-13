// Optional after the build when a diagram changes. The static site also works
// with just the original vector. Uses local Chrome, Playwright and sharp.
const fs = require('node:fs');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {chromium} = require('playwright');
const sharp = require('sharp');

async function run() {
  const folder = path.join(__dirname, 'findings');
  const browser = await chromium.launch({channel:'chrome', args:['--disable-background-networking']});
  try {
    for (const theme of ['dark','light']) {
      const page = await browser.newPage({colorScheme: theme});
      for (const name of fs.readdirSync(folder).filter(f=>f.endsWith('.svg'))) {
        const source = fs.readFileSync(path.join(folder,name),'utf8').replaceAll('\r\n','\n');
        const hash = createHash('sha256').update(source).digest('hex').slice(0,12);
        const dest = path.join(folder,name.slice(0,-4)+'-'+hash+'-'+theme+'.webp');
        const uri = await page.evaluate(async ({source,theme}) => {
          const scale = 2;
          const svg = source.replace(/width="(\d+)" height="(\d+)"/,(_,w,h)=>
            'width="'+w*scale+'" height="'+h*scale+'"');
          const img = new Image();
          img.style.colorScheme = theme;
          document.documentElement.style.colorScheme = theme;
          img.src = 'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(svg);
          await img.decode();
          const canvas = document.createElement('canvas');
          canvas.width = img.naturalWidth;
          canvas.height = img.naturalHeight;
          const ctx = canvas.getContext('2d');
          // Keep the fine rim and corners in the same texture as the plate.
          // The device then paints a simple image even during a crossfade.
          const {width, height} = canvas;
          ctx.beginPath();
          ctx.roundRect(0,0,width,height,28);
          ctx.clip();
          ctx.drawImage(img,0,0);
          ctx.strokeStyle = theme==='light'?'rgba(0,0,0,.1)':'rgba(255,255,255,.1)';
          ctx.lineWidth = 5;
          ctx.stroke();
          const [r,g,b] = ctx.getImageData(36,10,1,1).data;
          if ((r+g+b>384)!==(theme==='light')) throw Error('Expected '+theme+' background');
          return canvas.toDataURL('image/png');
        },{source,theme});
        const png = Buffer.from(uri.split(',')[1],'base64');
        const encoded = await sharp(png).webp({quality:92,smartSubsample:true,effort:5}).toBuffer();
        if (fs.existsSync(dest) && fs.readFileSync(dest).equals(encoded)) continue;
        fs.writeFileSync(dest,encoded);
        console.log(path.basename(dest),encoded.length);
      }
      await page.close();
    }
  } finally { await browser.close(); }
}
run().catch(e=>{console.error(e);process.exitCode=1});
