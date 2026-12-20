'use strict';
// Independent BFS. Exact rational arithmetic via cancellation: F=2^h_total/prod(roots).
// Primality: exhaustive 6k +/-1 trial division; all tested integers <2^53.
const assert=(x,msg)=>{if(!x)throw Error(msg||'assertion');};
const HIGH=5000000000000n, LOW=100000000000000n;
const prod=a=>a.reduce((x,y)=>x*y,1n);
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function frac(n,d){const g=gcd(n,d);return [n/g,d/g];}
function less(a,b){return a[0]*b[1]<b[0]*a[1];}
const cache=new Map();
function prime(p){
  assert(p>=2n && p<=LOW,'prime cap');
  const n=Number(p);assert(BigInt(n)===p,'exact integer conversion');
  if(cache.has(n))return cache.get(n);
  let ok=true;
  if(n%2===0)ok=n===2;
  else if(n%3===0)ok=n===3;
  else for(let d=5;d*d<=n;d+=6){if(n%d===0||n%(d+2)===0){ok=false;break;}}
  cache.set(n,ok);return ok;
}
function verify(A,B,E,cap,label){
  // Q=A/B, eps=1/E. Queue stores roots, power of two numerator, last label, depth.
  const queue=[[[],1n,1n,0]];
  let nodes=0,candidates=0,equal=0,over=0,depth=0,maxp=0n,maxbound=0n,minGap=[1n,1n];
  for(let j=0;j<queue.length;j++){
    const [roots,N,last,d]=queue[j],P=prod(roots),gapN=A*P-B*N,gapD=A*P;
    nodes++;depth=Math.max(depth,d);if(last>maxp)maxp=last;
    assert(gapN*E>gapD,'gap '+label);
    if(less([gapN,gapD],minGap))minGap=frac(gapN,gapD);
    const bound=BigInt(2*roots.length+4)*gapD*E/(gapN*E-gapD)-1n;
    if(bound>maxbound)maxbound=bound;
    assert(bound<=cap,'bound '+label);assert(nodes<=10000&&d<=100,'abort, NOT a proof');
    if(bound<=last)continue;
    assert(roots.length<30,'mask width');
    for(let mask=0;mask<(1<<roots.length);mask++){
      const chosen=roots.filter((_,i)=>mask>>i&1),remaining=roots.filter((_,i)=>!(mask>>i&1));
      const C=prod(chosen);let z=2n*C,h=2n;
      while(z-1n<=last){z*=2n;h*=2n;}
      while(z-1n<=bound){
        const p=z-1n;candidates++;
        if(prime(p)){
          const rr=[...remaining,p],NN=N*h,PP=prod(rr);
          const diff=A*PP-B*NN;
          if(diff>0n)queue.push([rr,NN,p,d+1]);
          else if(diff===0n)equal++;
          else over++;
        }
        z*=2n;h*=2n;
      }
    }
  }
  return {target:label,nodes,depth,max_bound:Number(maxbound),max_prime:Number(maxp),candidates,equal,over,min_gap:`${minGap[0]}/${minGap[1]}`};
}
// independent exact inequality check for residual budget.
function budget(E,M,S,high){
  const D=M*M*(M-S)*(high?2n**38n:1n);
  const num=S*(D/M)+S*S*(D/(M*M))+2n*S*(D/(M-S))+(high?D/(2n**38n):0n);
  assert(num*E<D);
}
budget(4n*10n**10n,150000000000n,1n,true);budget(10n**12n,10n**13n,3n,false);
const records=[verify(2n,1n,4n*10n**10n,HIGH,'Q=2')];
for(let a=1n;a<=37n;a++)records.push(verify(2n**(a+1n),2n**a+1n,10n**12n,LOW,'a='+String(a)));
console.log(JSON.stringify(records));
console.log('PASS',records.length,'targets',records.reduce((a,r)=>a+r.nodes,0),'states',records.reduce((a,r)=>a+r.candidates,0),'candidate labels');
