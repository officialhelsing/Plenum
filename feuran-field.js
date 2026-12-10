// Sample filaments in R⁴ once. Each grain carries a tint, radiance, size and phase.
export function makeField() {
  const points = new Float32Array(300000 * 8);
  let count = 0;
  let seed = 849732;
  function rand() {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed / 4294967296;
  }
  const { sin, cos, PI, pow, abs, sqrt } = Math;
  const tau = 2 * PI;
  const noise = () => rand() + rand() + rand() - 1.5;
  function dot(x, y, z, w, tint, light, size = 1, spread = 0) {
    if (spread) {
      x += spread * noise();
      y += spread * noise();
      z += spread * noise();
      w += spread * noise();
    }
    points[count++] = x;
    points[count++] = y;
    points[count++] = z;
    points[count++] = w;
    points[count++] = tint;
    points[count++] = light;
    points[count++] = size;
    points[count++] = rand();
  }
  function cubic(a, b, c, d, t) {
    const s = 1 - t;
    return s*s*s*a + 3*s*t*(s*b + t*c) + t*t*t*d;
  }
  // Each wing opens along a curved ridge. Its trailing edge winds through
  // the hidden axis, so the folds move past one another in projection.
  const wings = [
    [[.05,.11,.48,.67],[.12,.58,.48,.95],[.04,.30,.48,.67],[.09,.05,.37,.95]],
    [[.05,.32,.82,1.01],[.10,.41,.20,.52],[.05,.41,.74,1.01],[.06,-.24,-.08,.52]],
    [[.04,.37,.72,.96],[.08,.06,-.30,-.39],[.06,.22,.32,.65],[.02,-.32,-.62,-.67]]
  ];
  for (let k = 0; k < 3; k++) {
    const [a,b,c,d] = wings[k];
    for (let i = 0; i < 152; i++) {
      const v = (i + .5) / 152;
      const phase = tau * (v * 1.03 + k * .24);
      const feather = (i % 8) / 8;
      const trim = pow(v, 1.45) * (.27 + .08*k) + .057*sin(feather*PI);
      const power = (.13 + .69*rand()**2) * (i % 8 === 0 ? 1.75 : 1);
      for (let j = 0; j < 166; j++) {
        const t = (j + rand()) / 166;
        const u = t * (1 - trim);
        const arch = sin(PI*u), fold = phase - 3.8*u;
        const pleat = sin(2*PI*feather) * .009 * arch;
        const x = cubic(...a, u)*(1-v) + cubic(...c, u)*v + .049*arch*sin(fold) + pleat;
        const y = cubic(...b, u)*(1-v) + cubic(...d, u)*v + .032*arch*cos(fold) + pleat;
        const z = -.12 + .18 * arch*cos(fold) + .13*sin(5*u+k) + .12*v;
        const w = .30*arch*sin(fold+.9) + .17*u*cos(k*2+v) + .12*v;
        const rim = pow(abs(cos(fold+.3)), 12);
        const scatter = rand()**9;
        const spread = .001 + .012*rand()**4 + scatter**3 * (.09 + .12*t);
        const tint = .08 + .80*sin(fold - 1.5)**6 + scatter*.55;
        const light = (.015 + 1.05*sin(t*1.76)**1.77)*power*(.32 + .78*rim + .48*t**3)*(.25 + .75*sin(t*2.8))*(.2 + 1.4*rand()**3);
        const size = .88 + .48*rand() + scatter;
        for (const sign of [-1,1]) dot(sign*x,y,z,sign*w,tint,light,size,spread);
      }
    }
  }
  // Long barbs break away from the ridges in fans. A few grains travel
  // beyond the tips so there is no hard boundary between a vane and its dust.
  for (let k=0;k<3;k++) for(let i=0;i<17;i++) {
    const v = i/16;
    const [a,b] = wings[k];
    const u = .18 + v*.60, x0 = cubic(...a,u), y0 = cubic(...b,u);
    const endX = [.44+.30*v, .74+.29*v, .38+.50*v][k];
    const endY = [.28+.64*v, -.12+.57*v, -.74+.41*v][k];
    const curve = (k===2 ? -.15 : -.084);
    for (let j=0; j<437; j++) {
      const t = rand(), h = sin(PI*t);
      const f = (rand()-.5)*.027*h;
      const x = x0+(endX-x0)*t + h*(k===0?.069:.051) + f;
      const y = y0+(endY-y0)*t + h*curve + f;
      const z = -.05+.09*sin(3*v+4*t+k);
      const w = .16*cos(2*v+k)+h*.15*sin(k+t*3);
      for(const side of [-1,1]) dot(side*x,y,z,side*w,(i%4===0?.95:.14)+.22*t,
        (.04+.33*rand()**3)*h**.62,1+rand()**9,.001+.01*h+.081*rand()**10);
    }
  }
  // A hollow, bowed head. Higher density along the silhouette gives a rim of light.
  for (let i = 0; i < 5900; i++) {
    const u = 2*rand()-1, v = tau*rand();
    const r = sqrt(1-u*u) * (.88 + .13*u);
    const x = .060*r*cos(v), z = .058*r*sin(v);
    dot(x+.016*u,.205+.078*u-.20*x,.085+z-.019*u,.045*sin(2*v)*r,
      .76,.16*(.2+rand())*(.19+2.25*abs(cos(v))**10 + 1.8*Math.max(0,u)),1.05,.0035+rand()**9*.048);
  }
  // Flowing mantle, narrowing through the waist, then unravelling into dust.
  for (let i=0; i<185; i++) {
    const v = tau*rand(), strength = .1+.9*rand()**2;
    for (let j=0; j<178; j++) {
      const t = (j+rand())/178, h = sin(t*PI);
      const y = .16 - t*(.7+.43*abs(sin(v))**3);
      const r = .029 + .079*Math.exp(-(((t-.105)/.072)**2)) + .068*h*h + .029*t;
      const twist = v + 3.5*t + 1.2*sin(t*5);
      const x = r*cos(twist) + .035*sin(8*t)*h + .19*t**3*sin(2*v);
      const z = .068+.72*r*sin(twist);
      const w = .11*sin(2*v+.3)*h+.12*sin(5*t);
      dot(x,y,z,w,.58+.39*sin(v+3*t),strength*(1-t)**.62*(.29+1.18*rand()**3),
        .92 + rand()**6,.002 + .008*t + rand()**8 * (.035 + t*.12));
    }
  }
  // Fine streams fall away from the shoulders.
  for (const side of [-1,1]) for (let i=0; i<62; i++) {
    const v = i/62;
    for (let j=0; j<114; j++) {
      const t = (j + rand()) / 114;
      const x = cubic(.05,.156,.135+.075*v,.30+.11*v,t);
      const y = cubic(.093,.04,-.23,-.24-.20*v,t);
      dot(side*x,y,.085+.08*sin(v*6+t*3),.14*side*v,.49+.36*cos(v*6),
        (.2+rand()**3)*(.64-.42*t),1.02,.003+rand()**6*.051);
    }
  }
  // A cascade of narrow gold and silver threads extends the centre of the figure.
  for (let strand = 0; strand < 56; strand++) {
    const v = rand()*tau;
    for (let j=0;j<190;j++) {
      const t = (j+rand())/190, r = .018+.046*sin(4*t)**2;
      const a = v+6*t;
      dot(r*cos(a)+.053*sin(7*t)*t,.13-1.08*t,.06+r*sin(a),r*sin(a*2),
        .65+.3*cos(v),(.24+.48*rand())*(1-t)**.8,.94+rand()*.26,.002+.04*rand()**8);
    }
  }
  // The nimbus surrounds the head in a second plane, with a broken outer dial.
  for (let i=0; i<11000; i++) {
    const t = rand()*tau, layer = i%6;
    const r = [.174,.182,.197,.223,.226,.231][layer] + (layer===2 ? .02*rand() : .001*noise());
    if (layer === 2 && (t*120/tau)%1 > .16) continue;
    if (layer > 3 && sin(3*t+.6) < 0) continue;
    dot(r*cos(t),.229+r*sin(t)*.92,-.10+r*.27*sin(t),r*.47*cos(t),
      .95,(layer===0?.68:.22)*(.16+rand()**2),.91,.0008);
  }
  for (let i=0; i<9500; i++) {
    const t = rand()*tau, a = i%3, r = [.48,.485,.69][a];
    if (cos(4*t+a)<-.18) continue;
    dot(r*cos(t),.041+r*sin(t),-.20,.23*sin(2*t),.87,.17*(.15+rand()),.92,.0009);
  }
  for (let i=0; i<3800; i++) {
    const t = rand()*2-1;
    dot(0,t*.94,.05,.035*t,.88,rand()**3*.55*(1-t*t),1.15,.001 + .06*rand()**5);
  }
  // A diffuse corona, sampled separately from the sharp grains.
  const sharp = count / 8;
  for (let i=0; i<4300; i++) {
    const idx = 8*Math.floor(rand()*sharp);
    dot(...points.slice(idx,idx+5), .007+rand()*.011, 10+rand()*42);
  }
  return points.subarray(0,count);
}
