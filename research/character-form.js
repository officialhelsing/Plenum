import {renderer as surface} from './form-engine.js?v=1';
import {screen,layer} from './character-screen.js';

// Keep the existing geometry engine and its transitions. It only needs enough
// samples for the character grid. The final glyphs are drawn at display density.
export async function renderer(canvas){
  const frame=layer(), draw=await surface(frame);
  if(!draw)return null;
  const print=screen(canvas);
  return scene=>{
    const {w,h,density,day}=scene;
    const factor=Math.min(.5,425/w);
    draw({...scene,w:w*factor,h:h*factor,density:1});
    print(frame,w,h,density,day);
  };
}
if(typeof document==='undefined'){
  let draw;
  self.onmessage=async({data})=>{
    if(data.canvas){
      try{
        draw=await renderer(data.canvas);
        self.postMessage(draw?'ready':'still');
      }catch{self.postMessage('fallback')}
    }else if(draw){
      draw(data);self.postMessage('painted');
    }
  };
}
