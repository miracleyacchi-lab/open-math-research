// Exact arithmetic selector for SMALLWIDE's lower near band; no tangent-rank sampling.
// Node.js: node NearFlexibleSharp148.js [--records]
const emit = process.argv.includes('--records');
const counts = Array.from({length:12}, () => Array(6).fill(0));

function flow(a, raw, cap, U, sigma) {
  if (cap.some(v => v < 0) || cap.reduce((u,v) => u+v, 0) < sigma) return null;
  const D = Array(a+1).fill(0);
  for (let pass=0; pass<=a; ++pass) {
    let changed=false;
    for (let i=0; i<a; ++i) {
      const j=(i+a-1)%a;
      if (D[i]>D[j]+raw[i]) { D[i]=D[j]+raw[i]; changed=true; }
      if (D[j]>D[i]+cap[i]-raw[i]) { D[j]=D[i]+cap[i]-raw[i]; changed=true; }
      if (D[i]>D[a]+U[i]) { D[i]=D[a]+U[i]; changed=true; }
      if (D[a]>D[i]-2) { D[a]=D[i]-2; changed=true; }
    }
    if (!changed) {
      const y=D.slice(0,a).map(v=>v-D[a]);
      const sourceSlack=raw.map((v,i)=>v-y[i]+y[(i+a-1)%a]);
      if (y.some((v,i)=>v<2||v>U[i]||sourceSlack[i]<0||sourceSlack[i]>cap[i])) {
        throw Error('invalid proposed integer potential');
      }
      if (sourceSlack.reduce((u,v)=>u+v,0)!==sigma) throw Error('slack does not telescope');
      return {y,sourceSlack};
    }
  }
  return null;
}

for (let a=13; a<=24; ++a) for (let b=65; b<=599; ++b) {
  const L=a+b-2, row=counts[a-13];
  for (let c=L+5; c<=2*L-6; ++c) {
    const r=Math.ceil(a*b*c/(L+c)), sigma=r*(L+c)-a*b*c, E=a*b-r;
    if ((r-1)*(L+c)>=a*b*c || r*(L+c)<a*b*c || !Number.isSafeInteger(r*(L+c))) throw Error('ceil');
    let t=0; while(t<a && (t+1)*(L-t)<=E) ++t;
    const negative=E>t*L;
    const M=Array.from({length:a},(_,i)=>Math.floor((i+1)*r/a)-Math.floor(i*r/a));
    const d=M.map((m,i)=>m+M[(i+1)%a]-b);
    if (d.some((di,i)=>di<2 || 2*di+3>M[i])) continue;
    const e=M.map((m,i)=>c-m-M[(i+a-1)%a]), N=M.map((m,i)=>r-m-M[(i+a-1)%a]);
    const X=M.map((m,i)=>e[i]*(b-m)-N[i]);
    const U=M.map((m,i)=>m*d[i]-2);
    const balanced=M.map((_,i)=>Math.floor((i+1)*sigma/a)-Math.floor(i*sigma/a));
    let best=3, witness=null;
    for (let k=2; k<=a-2 && best>0; ++k) {
      const raw=[], cap=[], sharp=[];
      let good=true, bal=true, lower=-Infinity, upper=Infinity, prefix=0;
      for (let i=0; i<a; ++i) {
        const j=(i+a-1)%a, g=(i+k)%a, w=Math.min(e[g],e[(g+1)%a]);
        const z=M[i]-2*d[i]-3, H=Math.max(d[i],d[j])+1;
        if (w<d[i]+2 || Math.floor(z/(d[i]+1))<Math.ceil(z/w)) { good=false; break; }
        raw[i]=M[i]*d[i]-X[g];
        cap[i]=N[g]-M[i]-M[j]-e[g]*H;
        sharp[i]=cap[i]+H+e[g]-1;
        if (cap[i]<balanced[g]) bal=false;
        prefix+=raw[i]-balanced[g];
        lower=Math.max(lower,2-prefix); upper=Math.min(upper,U[i]-prefix);
      }
      if (!good) continue;
      if (bal && lower<=upper) { best=0; witness=null; break; }
      const old=best>1 && flow(a,raw,cap,U,sigma);
      if (old) { best=1; witness={k, ...old}; }
      else if (best>2) {
        const newGate=flow(a,raw,sharp,U,sigma);
        if (newGate) { best=2; witness={k, ...newGate}; }
      }
    }
    if (best<3) {
      row[2*best]++; if (negative) row[2*best+1]++;
      if (emit && witness) {
        const {k,y,sourceSlack}=witness, s=Array.from({length:a},(_,g)=>sourceSlack[(g+a-k)%a]);
        console.log(JSON.stringify({a,b,c,r,t,negative,best,k,y,s}));
      }
    }
  }
}
for (let i=0;i<12;i++) console.error(i+13,counts[i].join(' '));
console.error('TOTAL old oldNeg flex flexNeg sharp sharpNeg',
  counts.reduce((a,b)=>a.map((v,i)=>v+b[i]),Array(6).fill(0)).join(' '));
// Expected: 517391 408538 2488 2057 14146 11466.
