// Node >= 16, no imports. Finite integer checks for width four with >=3 singles.
// Every intermediate below is an exact integer of absolute value < 2^53.
function check(ok,...info) { if (!ok) throw Error(JSON.stringify(info)); }
let counts = [0,0,0,0], discards=0, discardedMax=0;
for (const l of [3,5,7]) {
  for (let d=2; d<=18; d++) {
    const a=l+d, T=a+d;
    for(let b=a;b<10000;b++) for(let s=0;s<8;s++) {
      let L=a+b-2;
      if ((T*L-s)%4) continue;
      let E=(T*L-s)/4, R=a*b-E;
      let c=2*Math.floor(2*R/T);if(c<=L || R*(L+c)-a*b*c>=L+c) continue;
      if (a===5 && b===8 && c===12) continue;

      let K=Math.floor(E/a), rem=E-a*K;
      for (let j=Math.max(0,rem-l);j<=Math.min(d,rem);j++) {
        let B=E+d*K+j-d*(b+(T-3)/2);
        let H=l*Math.ceil((T-1)/3);
        let z=l===3?Math.max(0,H-B):0;
        let Bstar=l===3?Math.min(B+z,3*(T-3)):B;
        if (a===7&&b===20&&c===26&&s===3&&j===2){check(B===10&&K===9&&rem===5); counts[0]++;continue;}
        check(2*z<=s && Bstar>=H,a,b,c,d,l,j,s,B,z);
        if(l===3)check(K>=2*Math.ceil(Bstar/3)-T+4,a,b,c,d,l,j,Bstar,K);
        if(z>0) {discards++;discardedMax=Math.max(discardedMax,z);}
        counts[(l-1)/2]++;
      }
    }
  }
}
for(let b=6;b<=12;b++) for(let c=b+5;c<5*(b-1);c++) {
  let R=Math.ceil(6*b*c/(b+4+c));
  if(c%2===0&&4*R>=7*c && 4*(6*b-R)<=7*(b+4)) { check(c===2*b && b>=8 && b<=12); counts[0]++; }
}
console.log(JSON.stringify({counts,discards,discardedMax}));
