/* Finite exact regression checks, not a proof of H2. Run: node audit.mjs */
function audit() {
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const prod=xs=>xs.reduce((a,b)=>a*b,1n);
  const factor=n=>{const r=[];for(let q=3;q*q<=n;q+=2){let j=0;while(n%q===0){j++;n/=q}if(j)r.push([q,j])}if(n>1)r.push([n,1]);return r};
  const divisors=n=>{let a=[1];for(const [q,j] of factor(n)){const old=a;a=[];let p=1;for(let i=0;i<=j;i++,p*=q)for(const d of old)a.push(d*p)}return a.sort((x,y)=>x-y)};
  const mu=n=>{const f=factor(n);return f.some(([q,j])=>j>1)?0:f.length%2?-1:1};
  const chi=n=>[1,7].includes(n%8)?1:-1;
  const phi=(base,m,d)=>{let num=1n,den=1n;for(const v of divisors(d)){const z=mu(d/v);if(z===0)continue;const f=BigInt(base)**BigInt(m*v)+1n;if(z===1)num*=f;else den*=f}check(num%den===0n,"cyclotomic");return num/den};
  const cart=axes=>axes.reduce((all,axis)=>all.flatMap(row=>axis.map(x=>[...row,x])),[[]]);
  const A=(n,eps)=>(1n<<BigInt(n))+BigInt(eps)*(1n<<BigInt((n+1)/2))+1n;
  const signed=(s,R,eps)=>{let n=1n,d=1n;for(const v of divisors(R)){const z=mu(R/v);if(!z)continue;const a=A(s*v,eps*chi(v));if(z===1)n*=a;else d*=a}check(n%d===0n,"signed integer");return n/d};
  const counts={partitions:0,groupEquations:0,signedFactorizations:0,signedNegativeGaps:0,signedTransports:0,parityProfiles:0,oddParityPowerBounds:0,characterProfiles:0,characterTwoSidedBounds:0,residueWindows:0,primePowerCoefficients:0,geometricChecks:0};
  for(let u=1;u<=141;u+=2){
    const fs=factor(u), ds=divisors(u);
    for(const d0 of ds){
      const kmap=new Map(factor(d0));
      const axes=fs.map(([q,j])=>{const k=kmap.get(q)||0;return [{i:Array.from({length:k+1},(_,i)=>i),a:q**k,r:1},...Array.from({length:j-k},(_,h)=>({i:[k+1+h],a:q**(k+h),r:q}))]});
      const seen=[];
      for(const row of cart(axes)){
        const members=cart(row.map(x=>x.i)).map(es=>es.reduce((p,i,k)=>p*fs[k][0]**i,1));
        seen.push(...members);
        const a=row.reduce((p,x)=>p*x.a,1),R=row.reduce((p,x)=>p*x.r,1);
        check(a%d0===0,"base cut");
        for(const b of [1,2,4])for(const beta of [2,5]){
          check(prod(members.map(d=>phi(beta,b,d)))===phi(beta,b*a,R),"group identity");
          counts.groupEquations++;
        }
        const bp=signed(a,R,1),bm=signed(a,R,-1);
        check(bp*bm===phi(2,2*a,R),"signed product");
        counts.signedFactorizations++;
        if(a>=7&&mu(R)===-1){
          const deg=divisors(R).filter(d=>mu(d)!==0).length; // degree uses product q-1, not divisor count
          const D=a*factor(R).reduce((v,[q])=>v*(q-1),1),scale=1n<<BigInt(D);
          check(bm>scale&&2n*bp>scale,"negative signed gap");
          counts.signedNegativeGaps++;
        }
      }
      check(seen.sort((x,y)=>x-y).join(",")===ds.join(","),"partition");
      counts.partitions++;
    }
  }
  for(let s=1;s<=41;s+=2)for(let q=1;q<=41;q+=2)for(const eps of [-1,1]){
    check(A(s*q,eps*chi(q))%A(s,eps)===0n,"signed transport");
    counts.signedTransports++;
  }
  const vals=[0,1,2,3,4,5];
  for(let r=0;r<=4;r++)for(const Ls of cart(Array.from({length:r},()=>vals))){
    const axes=Ls.map(L=>Array.from({length:L+1},(_,i)=>i));
    const G=axes.reduce((v,a)=>v*a.length,1);
    let pos=0;for(const row of cart(axes))if(row.filter(i=>i!==0).length%2===0)pos++;
    check(2*pos===G+Ls.reduce((p,L)=>p*(1-L),1),"parity formula");
    const active=Ls.filter(L=>L>0);
    if(active.length%2===0)check(2*pos>=G,"even axes");
    if(active.length%2===1&&active.length>=3){
      check(BigInt(pos)**BigInt(active.length)>=BigInt(G)**BigInt(active.length-1),"odd axes");
      counts.oddParityPowerBounds++;
    }
    for(const L of active)check(pos*(L+1)>=G,"pair count");
    counts.parityProfiles++;
    for(const signs of cart(Array.from({length:r},()=>[-1,1]))){
      // Offset array is [0] for no active axis, and [0,0,1,...,L-1] otherwise.
      const offsets=Ls.map(L=>L===0?[0]:[0,...Array.from({length:L},(_,i)=>i)]);
      let plus=0,minus=0;
      for(const row of cart(offsets)){
        const val=row.reduce((p,i,h)=>p*(i%2?signs[h]:1),1);
        if(val===1)plus++;else minus++;
      }
      check(plus+minus===G&&2*plus>=G,"positive character bias");
      if(Ls.some((L,h)=>L>=2&&signs[h]===-1)){
        check(4*plus>=G&&4*minus>=G,"two-sided character mass");
        counts.characterTwoSidedBounds++;
      }
      counts.characterProfiles++;
    }
  }
  for(let k=2;k<=18;k++)for(const q of [5,7,11,13,17,19,23,29,31])for(let i=0;i<=11;i++){
    const bad=j=>{const m=(1n<<BigInt(k))*BigInt(q)**BigInt(j);return m%3n===2n||m%5n===4n||m%10n===6n};
    const m=(1n<<BigInt(k))*BigInt(q)**BigInt(i);
    if(m>=7n){check(bad(i)||bad(i+1),"prime-power residue windows");counts.residueWindows++}
  }
  for(let j=1;j<=10000;j++){
    check(3*(j*(j-1)+2)>=2*j*(j+1),"alpha_j >= (j+1)/3");
    counts.primePowerCoefficients++;
  }
  for(let m=7;m<=1000;m++){
    // For x=2^-m: S0=x^3/(1-x^2), 2*S0<x^2; signed tail 2*S0<x^2 as well.
    const B=1n<<BigInt(m);
    check(2n*B<B*B-1n,"small geometric tail");
    check(B>43n,"first-parent gap");
    check(2n*(B*B-1n)>(B+2n)*(B+2n),"one zero-charge positive group");
    counts.geometricChecks++;
  }
  return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({counts:a,replayEqual:true},null,2));
