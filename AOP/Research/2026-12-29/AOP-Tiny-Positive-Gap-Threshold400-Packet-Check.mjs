// Exact scalar packet check; node AOP-Tiny-Positive-Gap-Threshold400-Packet-Check.mjs
// No tensor, rank, format, owner-tuple or Jacobian is enumerated.
import assert from 'node:assert/strict';
const TYPES = [
  // name, class, degree bound, upper O numerator, denominator, additive bound
  ['early-d1',1n,13n,1126n,1000n,0n],
  ['even-t3-d3',3n,14n,2376n,1000n,0n],
  ['odd-t3-d3',3n,23n,1n,1n,1n],
  ['even-t456-d3',3n,19n,2n,1n,0n],
  ['odd-t456-d1',1n,14n,1n,2n,4n],
  ['odd-t456-d3',3n,26n,3n,2n,0n],
];
const min = (x,y) => x<y?x:y;
const max = (x,y) => x>y?x:y;
const ceil = (x,y) => (x+y-1n)/y;
const pc = (d,p) => p*(p-d-1n);
const cases=[];
for(const [name,d,D,num,den,add] of TYPES){
  const maxO = num*999n/den+add;
  let minLeft=999n, maxFilled=0n, maxPlain=0n, minSlack=999999n;
  for(let O=1n; O<=maxO; O++){
    const B=max(400n,ceil((O-add)*den,num));
    assert(B>=400n && B<=999n && O*den<=num*B+add*den);
    assert(B===400n || O*den>num*(B-1n)+add*den);
    let left=B/2n, cost=O;
    const stars=new Map();
    function size(s,n){ if(n>0n) stars.set(s,(stars.get(s)??0n)+n); }
    function fill(p,n){
      assert(p>=d+2n && n>0n && n*pc(d,p)<=cost);
      cost-=n*pc(d,p); left-=n*p; maxFilled=max(maxFilled,p);
      for(let j=1n; j<p; j++) size(2n*j,n);
    }
    let p=d+2n;
    while(2n*pc(d,p)<=O) p++;
    if(p>d+2n) fill(p-1n,2n);
    p=d+2n;
    while(pc(d,p)<=cost) p++;
    for(--p; p>=d+2n; p--) { const n=cost/pc(d,p); if(n>0n) fill(p,n); }
    const leftovers=cost;
    left-=(d+2n)*leftovers;
    if(leftovers>0n) maxFilled=max(maxFilled,d+2n);
    size(d*(d+2n)+1n,leftovers); // stated exact-one packet, unsplit
    cost-=leftovers;
    assert.equal(cost,0n);
    assert(left>0n && left>=(D-1n)*(d+2n),name+' '+O);
    minLeft=min(minLeft,left);
    const N=(left-D+1n)/(d+1n);
    assert(N>0n);
    const pPlain=ceil(left,N);
    assert(pPlain<=6n,name+' '+O);
    maxPlain=max(maxPlain,pPlain);
    let remaining=d*left, realized=0n;
    for(const [size,n] of [...stars.entries()].sort(([x],[y])=>x<y?-1:x>y?1:0)){
      const slack=remaining+size-D*(size-1n);
      assert(slack>0n,name+' '+O+' slot '+size);
      minSlack=min(minSlack,slack);
      remaining+=n*size; realized+=n*size;
    }
    assert.equal(realized,d*(B/2n-left)+O);
    // For larger b with the same O, reuse the same filled packets.  The
    // ordinary group bound p<=6 continues: M >= 6(D+d)/[6-(d+1)]
    // implies 6 floor((M-D+1)/(d+1)) >= M, by integer rounding.
    assert(left*(6n-(d+1n))>=6n*(D+d-1n));
  }
  const row=[name,maxO,minLeft,maxFilled,maxPlain,minSlack].map(String);
  assert(maxFilled<=36n);
  cases.push(row);
}
assert.equal(cases.reduce((n,row)=>n+BigInt(row[1]),0n),8496n);
console.log(cases.map(row=>row.join('\t')).join('\n'));
