// Project a raster into a monospace print. Each cell samples the moving
// surface itself, so the text respects depth, lighting and occlusion.
const ramp='..,:;-~=+!i/+*xvXzOX08%#&@';
function layer(){
  return typeof OffscreenCanvas === 'function' ? new OffscreenCanvas(1,1) : document.createElement('canvas');
}
export function screen(target,kind='surface'){
  const raster=layer();
  const read=raster.getContext('2d',{willReadFrequently:true});
  const pen=target.getContext('2d');
  let last='';
  let cols,rows,dx,dy,unit,weight;
  const wire=kind!=='surface';
  return function print(src,w,h,density,day=false){
    if(!w||!h)return;
    const signature=[w,h,density].join('-');
    if(last!==signature){
      last=signature;
      const scale=Math.min(2.25,Math.max(1.55,density),Math.sqrt(2700000/(w*h)));
      const width=target.width=Math.max(1,Math.round(w*scale));
      const height=target.height=Math.max(1,Math.round(h*scale));
      const pitch=wire?Math.max(2.7,w/142):Math.min(5.55,Math.max(3.55,w/174));
      cols=Math.round(w/pitch);rows=Math.round(h/(pitch*1.48));
      dx=width/cols;dy=height/rows;
      // Use a normal monospaced font in worker and document contexts alike.
      const font=dx/.602;
      pen.font=(wire?'bold ':'')+font+'px monospace';
      pen.textBaseline='middle';
      unit=pen.measureText('M').width;
      pen.setTransform(dx/unit,0,0,1,0,0);
      raster.width=cols*3;raster.height=rows*3;
      read.imageSmoothingEnabled=true;
      read.imageSmoothingQuality='low';
      weight=new Float32Array(cols*rows);
    }
    const W=raster.width,H=raster.height;
    read.clearRect(0,0,W,H);
    read.drawImage(src,0,0,W,H);
    const pixels=read.getImageData(0,0,W,H).data;
    pen.clearRect(0,0,unit*cols+1,target.height);
    for(let r=0,j=0;r<rows;r++){
      for(let q=0;q<cols;q++,j++){
        let sum=0,peak=0;
        const index=(r*W+q)*12;
        for(let y=0;y<3;y++){
          for(let i=index+y*W*4,end=i+12;i<end;i+=4){
            const sample=wire ? pixels[i+3] : day ? 255-pixels[i+1] : pixels[i+1];
            sum+=sample;if(sample>peak)peak=sample;
          }
        }
        weight[j]=wire?Math.min(1,peak/555+sum/1480):Math.min(1,(sum/9*.75+peak*.25)/181);
      }
    }
    const inks=day?['#96978e','#63645f','#343631','#10110e']:['#63655e','#969891','#d5d7cf','#fffff8'];
    const bands=['','','',''];
    for(let r=0,j=0;r<rows;r++){
      bands.fill('');
      for(let q=0;q<cols;q++,j++){
        const t=weight[j];
        let ink=-1,g=' ';
        if(t>.021){
          const intensity=wire?t:Math.pow(t,1.12);
          ink=intensity<.18?0:intensity<.36?1:intensity<.61?2:3;
          const ix=Math.min(ramp.length-1,Math.floor(intensity*ramp.length));
          g=ramp[ix];
          if(wire){
            const x=weight[j+1]-weight[j-1],y=weight[j+cols]-weight[j-cols];
            g=t<.12?'.':t>.86?'#':t>.7?'O':t>.55?'+':Math.abs(x)>2*Math.abs(y)?'|':Math.abs(y)>2*Math.abs(x)?'-':x*y>0?'/':'\\';
          }
        }
        for(let k=0;k<4;k++)bands[k]+=k===ink?g:' ';
      }
      for(let k=0;k<4;k++) {
        const line=bands[k].trimEnd();
        if(!line.length)continue;
        const start=line.search(/\S/);
        pen.fillStyle=inks[k];pen.fillText(line.slice(start),start*unit,(r+.5)*dy);
      }
    }
  };
}
export {layer};
