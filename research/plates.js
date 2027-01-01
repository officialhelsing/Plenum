// Decorative studies keyed to the subject, never a numerical plot or proof.
// All paths are deterministic functions of the record and elapsed visible time.
const {sin,cos,sqrt,PI}=Math, tau=2*PI;
export const pigments = {
  'boolean-complexity-rigidity-iii':'ice',
  'branching-programs-for-large-circuit-size':'violet',
  'flat-bias-conjecture':'amber',
  'two-readers-on-short-paths':'ice',
  'halfway-conjecture':'amber',
  'reciprocal-branching':'jade',
  'common-miss-conjecture':'rose',
  'finite-determination':'violet',
  'two-forbidden-words':'ice',
  'sparse-audit-disproof':'amber',
  'hitting-progressions':'rose',
  'pointwise-quadratic-recovery':'violet',
  'sparse-audit-conjecture':'jade',
  'three-color-one-defect-repair':'ice',
  'projective-simplex':'violet',
  'five-point-deletion-counts':'amber',
  'prime-shifted-cofactors':'jade',
  'a-billion-tokens-later':'ice',
  'root-orbit-precision':'rose',
  'least-moduli':'jade',
  'largest-shifted-cofactors':'violet',
  'mersenne-expansions':'ice',
  'mersenne-moduli':'amber',
  'pentagon-gluings':'rose',
  'residue-classes':'jade',
  'exact-upper-band':'violet',
  'minimal-prime-filters':'ice'
};

export function engrave(ctx,id,colors,seconds) {
  const color=colors[pigments[id]], light=colors.ink, t=seconds*.34;
  const times=(n,f)=>{for(let i=0;i<n;i++)f(i,i/n)};
  const dot=(x,y,r=1.6,c=color,a=1)=>{
    ctx.beginPath();ctx.arc(x,y,r,0,tau);ctx.globalAlpha=a;ctx.fillStyle=c;ctx.fill();
  };
  const draw=(a,c=color,width=.78)=>{
    ctx.globalAlpha=a;ctx.strokeStyle=c;ctx.lineWidth=width;ctx.stroke();
  };
  const stroke=(p,q,a=.55,c=color,width)=>{
    ctx.beginPath();ctx.moveTo(...p);ctx.lineTo(...q);draw(a,c,width);
  };
  const path=(n,f,a=.58,c=color,width)=>{
    ctx.beginPath();
    for(let j=0;j<=n;j++)ctx.lineTo(...f(j/n,j));
    draw(a,c,width);
  };
  const oval=(x,y,w,h,rotation=0,a=.5,c=color)=>{
    ctx.beginPath();ctx.ellipse(x,y,w,h,rotation,0,tau);draw(a,c);
  };
  const polar=(r,u)=>[r*cos(u),r*sin(u)];
  const pent=(x,y,r,a,i)=>[x+r*cos(a+tau*i/5),y+r*sin(a+tau*i/5)];
  const knot=(k,a)=>{
    const p=polar(67+14*cos(3*a+t*.23),a*2+k*.032);
    return [1.58*p[0],p[1]*.78+16*sin(3*a+t*.23)];
  };
  ctx.lineCap='round';ctx.lineJoin='round';
  switch(id) {
    case 'two-readers-on-short-paths':
      // Two waves pass through common stations at different depths.
      for(const s of [-1,1]){
        const wave=(u,v)=>[u*294-147,s*(45*sin(tau*u-t*.52)+v*24*cos(PI*3*u-t*.3))];
        times(26,(i,k)=>path(76,u=>wave(u,k-.5),.16+.43*k,s===1?color:colors.amber));
        times(11,(i,k)=>dot(...wave(i/10,0),i%5===0?2.6:1.4,light,.85));
      }
      break;
    case 'halfway-conjecture':
      times(39,(i,k)=>{
        const a=t*.32+PI*k;
        const f=u=>[u*262-131,(1-u*u)*34*cos(a)+34*sin(a)*sin(PI*u)*u+(u-.5)*2*(k-.5)*77];
        path(60,f,.26+.41*cos(k*PI)**2);
        dot(...f(1),1.26);
      });
      stroke([0,-79],[0,79],.35,light);
      times(7,(i,k)=>dot(0,k*163-70,2.1,light));
      break;
    case 'reciprocal-branching': {
      function fan(x,y,a,r,n) {
        const q=[x+r*cos(a),y+r*sin(a)];
        stroke([x,y],q,.36+.09*n,color,.59+n*.12);
        if(n===0)dot(...q,1.15,light,.8);
        else for(const s of [-1,1])fan(...q,a+s*(.55+.06*sin(t+.4*n)),r*.706,n-1);
      }
      for(const s of [0,PI])fan(0,0,s,47,6);
      dot(0,0,2.8,light);break;
    }
    case 'common-miss-conjecture':
      times(85,(i,k)=>{
        const a=tau*k, p=[139*cos(a),79*sin(a)];
        const b=a+.58+.12*sin(t+3*a);
        const q=[47*cos(b),29*sin(b)];
        stroke(p,q,.42+.27*sin(5*a+t),color,.9);dot(...p,1.17);
        if(i%4===0)dot(...q,1.3,light);
      });
      break;
    case 'finite-determination':
      times(22,(i,k)=>{
        const r=24+52*k, phase=t*.31+k*PI;
        oval((k-.5)*135,0,r*.69,r,phase,.28+.35*k);
        dot((k-.5)*135+r*.69*cos(phase),r*.69*sin(phase),1.7,light);
      });break;
    case 'two-forbidden-words':
      for(const s of [-1,1])times(13,(i,k)=>{
        const d=3.25*i;
        times(12,(j,v)=>{
          const a=(j+1)*.48+t;
          const x=24*j-132,y=s*(14+d+12*sin(a+k*2));
          const r=3.2+1.5*cos(a-2*k);
          if(((i*7+j*3+(j>9&&s>0?1:0))%5)<2)stroke([x-r,y],[x+r,y],.9,color,1.5);
          else dot(x,y,1.45,j===10?light:color,.86);
        });
      });break;
    case 'sparse-audit-disproof':
    case 'sparse-audit-conjecture': {
      const torn=id.endsWith('disproof');
      times(21,(i,u)=>times(13,(j,v)=>{
        const a=i-10,b=j-6;
        const shift=torn?Math.sign(a+.45*b+.1)*(10+4*sin(t+b*.32)):0;
        const x=a*12+shift+2.7*b, y=b*10+10*sin(.32*a+t+v)+(torn?-.36*shift:3*cos(4*u+t));
        if(torn&&Math.abs(a+b*.45)<.65)stroke([x,y],[x-shift*1.1,y+6],.66,light);
        if(!torn&&((i*13+j*3)%19<2))oval(x,y,4,4,0,.85,light);
        dot(x,y,1.12+1.18*(.5+.5*cos(a-.6*b-t)),color,.48+.52*v);
      }));break;
    }
    case 'hitting-progressions':
      times(13,(i,u)=>{
        const x=22*i-132, offset=sin(t+i*.51)*9;
        stroke([x,offset-60],[x,offset+60],.19);
        times(11,(j,v)=>dot(x,offset+12*j-60,((j+3*i)%13<2)?3:1.1,((j+3*i)%13<2)?light:color));
      });
      times(6,(i,u)=>path(12,(v,j)=>[22*j-132,12*((i*2+j*3)%11)-60+sin(t+j*.51)*9],.5));
      break;
    case 'pointwise-quadratic-recovery':
      times(36,(i,k)=>{
        const a=t*.5+tau*k;
        const f=u=>[280*u-140,116*(u-.5)**2*(1+.8*sin(a))+(u-.5)*105*cos(a)-22];
        path(60,f,.2+.48*(sin(a)+1)*.5);
        dot(...f(.5+.39*sin(a)),1.65,light,.84);
      });break;
    case 'three-color-one-defect-repair':
      times(11,(i,u)=>times(5,(j,v)=>{
        const a=(i-5)*25,b=(j-2)*25;
        const m=(i===5&&j===2);
        ctx.save();ctx.translate(a,b);ctx.rotate(m?.785+.21*cos(t):.07*sin(t+v*4+u*5));
        const c=[color,colors.rose,colors.amber][(i+j*2)%3];
        ctx.beginPath();ctx.rect(-9,-9,18,18);draw(.78,m?light:c,1.1);
        stroke([-9,9],[9,-9],.45,c);
        dot(-4,-4,m?2:1.22,c);ctx.restore();
      }));break;
    case 'projective-simplex':
      for(const s of [-1,1]){
        const ring=i=>[-s*50+75*cos(i*tau/7+t*.17*s),75*sin(i*tau/7+t*.17*s)];
        times(7,i=>{times(3,j=>stroke(ring(i),ring(i+j+1),.52));dot(...ring(i),3.35,light)});
      }break;
    case 'five-point-deletion-counts':
      times(5,i=>{
        const start=polar(59,tau*i/5+t*.2);
        const origin=[start[0]*1.56,start[1]];
        times(5,j=>{
          const p=polar(59,tau*j/5+t*.2);
          const end=[p[0]*1.56,p[1]];
          if(i<j)stroke(origin,end,.52);
        });
        times(7,(n,k)=>oval(...origin,5+20*k,5+20*k,0,.23+.51*(1-k)));
        dot(...origin,3.85,i===0?light:color);
      });break;
    case 'prime-shifted-cofactors':
      times(3,(i,k)=>{
        const x=(i-1)*68;
        times(19,(j,v)=>oval(x,0,22+40*v,64-v*22,.65*sin(t*.5+k*tau+v),.38));
        dot(x,0,2.4,light);
      });break;
    case 'a-billion-tokens-later':
      times(118,(i,k)=>{
        const x=k*304-150, y=16*sin(k*13+t);
        const r=54*(.15+.82*(.5+.5*cos(k*18-t))**2)*(.55+.45*cos(i*37.4)**2)+10;
        stroke([x,y-r],[x,y+r],.18+.69*cos(i*24.5)**2,color,1.05);
        if(i%4===0)dot(x,y-r,1.12,light);
      });break;
    case 'root-orbit-precision':
      times(9,(i,k)=>{
        const a=tau*k+t*.2;
        const proj=(a,r)=>[1.56*r*cos(a),r*sin(a)];
        const fork=(a,r,spread,n)=>{
          for(const sign of [-1,1]){
            const b=a+sign*spread;
            stroke(proj(a,r),proj(b,r+17),.71);
            if(n>0)fork(b,r+17,spread*.49,n-1);
            else dot(...proj(b,r+17),1.36,light,.83);
          }
        };
        stroke([0,0],proj(a,23),.5);fork(a,23,.18,2);
      });dot(0,0,3,light);break;
    case 'least-moduli':
      times(15,(i,k)=>{
        const r=15+68*k;
        oval(0,0,r*1.6,r,0,.28);
        times(4,j=>{
          const u=t*.46/(1+k)+tau*j/4+6*k;
          dot(1.6*r*cos(u),r*sin(u),1.75,j===0?light:color);
        });
      });break;
    case 'largest-shifted-cofactors':
      times(49,(i,k)=>{
        const m=sin(t*.7+k*5);
        const f=u=>[288*u-144,52*cos(PI*(u+.15*k)+.18*t)+24*m];
        path(44,f,.3+.34*k);
        if(i%3===0)dot(...f(.05+.9*k),1.55,light);
      });break;
    case 'mersenne-expansions':
      times(26,(i,k)=>path(137,u=>knot(i-12,u*tau),.17+.34*k));
      times(13,(i,k)=>dot(...knot(0,k*tau+.08*t),1.75,light));break;
    case 'mersenne-moduli':
      times(127,(i,k)=>{
        const xy=a=>[135*cos(a),77*sin(a)];
        stroke(xy(k*tau),xy(2*k*tau+t*.28),.32,color,.68);
        dot(...xy(k*tau),.92,light,.88);
      });break;
    case 'pentagon-gluings':
      times(5,(i,k)=>{
        const a=tau*k+t*.11,x=92*cos(a),y=42*sin(a);
        times(6,j=>path(5,(v,n)=>pent(x,y,38-j*3,a+t*.3+j*.07,n),.38+.09*j));
        times(5,j=>dot(...pent(x,y,38,a+t*.3,j),1.75,light));
      });break;
    case 'residue-classes':
      times(9,(i,k)=>{
        const x=(i-4)*31;
        times(3,j=>oval(x,0,14+j*4,68-j*4,.18*sin(t+k*tau),.4));
        times(8,(j,v)=>{const a=v*tau+t*.42+3*k;dot(x+15*cos(a),65*sin(a),1.9,j===0?light:color)});
      });break;
    case 'exact-upper-band':
      times(38,(i,k)=>{
        const f=u=>[286*u-143,61-116*sin(PI*u)*(.08+.89*k)-17*k+7*cos(t+u*8)*(1-k)];
        path(75,f,.22+.42*k);
        if(i%2===0)dot(...f(.46+.39*sin(t*.46+k*4)),1.7,light);
      });break;
    case 'minimal-prime-filters':
      times(8,(i,k)=>{
        const x=(i-3.5)*32;
        oval(x,0,28,73,.31*sin(k*4+t*.45),.72);
        times(31,(j,u)=>{const a=t*.42+u*tau+i*.7;dot(x+26*cos(a),67*sin(a),1.23,j===0?light:color,.67)});
      });break;
  }
  ctx.globalAlpha=1;
}
