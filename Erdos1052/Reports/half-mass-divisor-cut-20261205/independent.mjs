// Independent integer-arithmetic replay. No library rational arithmetic.
// The finite tests are regressions, not proof of the general statements.
import assert from 'node:assert/strict';
const C={}; const tick=k=>C[k]=(C[k]??0)+1;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const divs=n=>{let d=[];for(let i=1;i*i<=n;i++)if(n%i===0){d.push(i);if(i*i!==n)d.push(n/i)}return d.sort((a,b)=>a-b)};
const primes=n=>{let r=[];for(let p=2;p*p<=n;p++)while(n%p===0){r.push(p);n/=p}if(n>1)r.push(n);return r};
for(const beta of [2n,5n])for(let n=8;n<=300;n++){
  let M=beta**BigInt(Math.ceil(n/2));
  // (1+1/4M)(1+1/3M) < 1+1/M
  assert((4n*M+1n)*(3n*M+1n)<12n*M*(M+1n));tick('interval');
  if(beta===2n){
    // (1+1/8M)(1+2/M²) < 1+1/3M
    assert(3n*(8n*M+1n)*(M*M+2n)<8n*M*M*(3n*M+1n));tick('loss');
  }
  for(let t=1;t<n;t++){assert(beta**BigInt(Math.min(t,n-t))<=M);tick('denominator_splits')}
}
for(let N=8;N<=6000;N++){
  let b=1,u=N;while(u%2===0){u/=2;b*=2}if(b===4)continue;
  const pf=primes(u),qs=[...new Set(pf)];
  const ds=divs(N).filter(d=>(N/d)%2===1);
  for(const n of new Set([8,9,10,N,Math.max(8,Math.floor(N/2)),Math.max(8,2*Math.floor(Math.sqrt(N))),Math.max(8,3*Math.floor(Math.sqrt(N)))])){
    if(n>N)continue;let L=Math.ceil(n/2)+2;
    const G=ds.filter(d=>d>=L);assert(G.length);
    let g=G.reduce(gcd);tick('gcd_profiles');
    if(g<n)continue;
    if(!(g===N||(b>=8&&qs.length===1&&qs[0]>=5&&pf.length>=2&&g*qs[0]===N)))continue;
    tick('classified_profiles');
    if(b>=L){assert(u===1);tick('base_cap')}
    if(pf.length>=2){if(g===N){assert(b*N<L**2);tick('square_cap')}else if(pf.length>=3){assert(b*b*N<L**3);tick('cube_cap')}else tick('square_exception')}
  }
}
for(let n=8;n<=200;n++){
  let M=2n**BigInt(Math.ceil(n/2));
  for(let m=Math.ceil(n/2)+3;m<Math.ceil(n/2)+8;m++){
    let A=2n**BigInt(m),D=2n*A*A;
    for(const s of [-1n,1n]){let f=D+s*2n*A+1n;
      assert(f*4n*M>(4n*M-1n)*D&&f*4n*M<(4n*M+1n)*D);
      assert(f*(3n*M+1n)>(M-1n)*3n*D&&f*(3n*M+1n)<(M+1n)*3n*D);
      assert(4*m+2>4*Math.ceil(n/2)+10);tick('signed_interval');
    }
  }
}
console.log(JSON.stringify(Object.fromEntries(Object.entries(C).sort(([a],[b])=>a.localeCompare(b))),null,2));
