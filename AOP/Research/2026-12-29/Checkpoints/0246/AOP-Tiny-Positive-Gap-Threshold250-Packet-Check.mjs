// Exact scalar menu only. Run with node. No tensor, owner tuple or format scan.
import assert from 'node:assert/strict';
const TYPES = [
 // name, class, degree, upper O coefficient numerator/denominator, additive cap,
 // b_min, required b parity (-1 arbitrary), actual M minus floor(b/2).
 ['early-d1',1n,13n,1126n,1000n,0n,250n,-1n,0n],
 ['even-t3-d3',3n,16n,2376n,1000n,0n,250n,0n,1n],
 ['odd-t3-d3',3n,23n,1n,1n,1n,499n,1n,2n],
 ['even-t456-d3',3n,14n,2n,1n,0n,250n,0n,1n],
 ['odd-t456-d1',1n,14n,1n,2n,4n,251n,1n,0n],
 ['odd-t456-d3',3n,17n,3n,2n,0n,251n,1n,2n],
];
const min=(x,y)=>x<y?x:y, max=(x,y)=>x>y?x:y;
const ceil=(x,y)=>(x+y-1n)/y, pc=(d,p)=>p*(p-d-1n);
const cases=[];
for(const [name,d,D,num,den,add,base,parity,offset] of TYPES){
 const last=parity===0n?998n:999n;
 const maxO=num*last/den+add;
 let minLeft=999n,maxFilled=0n,maxPlain=0n,minSlack=999999n,alternate=0n;
 for(let O=1n;O<=maxO;O++){
  let B=max(base,ceil((O-add)*den,num));
  if(parity>=0n && B%2n!==parity) B++;
  const stride=parity>=0n?2n:1n;
  assert(B>=base && B<=last && O*den<=num*B+add*den);
  assert(B-stride<base || O*den>num*(B-stride)+add*den);
  const M=B/2n+offset;
  function trial(pFirst){
   let left=M,cost=O,biggest=0n;
   const stars=new Map();
   function size(s,n){if(n>0n)stars.set(s,(stars.get(s)??0n)+n);}
   function fill(p,n){
    assert(p>=d+2n && n>0n && n*pc(d,p)<=cost);
    cost-=n*pc(d,p); left-=n*p; biggest=max(biggest,p);
    for(let j=1n;j<p;j++)size(2n*j,n);
   }
   if(pFirst>=d+2n)fill(pFirst,2n);
   let p=d+2n;
   while(pc(d,p)<=cost)p++;
   for(--p;p>=d+2n;p--){const n=cost/pc(d,p);if(n>0n)fill(p,n);}
   const leftoverCost=cost;
   left-=(d+2n)*leftoverCost;
   if(leftoverCost>0n)biggest=max(biggest,d+2n);
   size(d*(d+2n)+1n,leftoverCost); // exact-one shape left UNSPLIT
   cost-=leftoverCost; assert.equal(cost,0n);
   if(left<(D-1n)*(d+2n))return null;
   if(left*(6n-(d+1n))<6n*(D+d-1n))return null; // monotone plain length
   const nPlain=(left-D+1n)/(d+1n);
   if(nPlain<1n || ceil(left,nPlain)>6n)return null;
   let rem=d*left,filled=0n,slack=999999n;
   for(const [s,n] of [...stars.entries()].sort(([x],[y])=>x<y?-1:x>y?1:0)){
    if(rem+s<=D*(s-1n))return null;
    slack=min(slack,rem+s-D*(s-1n)); rem+=n*s; filled+=n*s;
   }
   assert.equal(filled,d*(M-left)+O);
   return {left,biggest,slack,plain:ceil(left,nPlain)};
  }
  let pMax=d+2n;
  while(2n*pc(d,pMax)<=O)pMax++;
  pMax--;
  let result=null;
  for(let q=pMax;q>=d+1n;q--){
   result=trial(q);
   if(result){if(q!==pMax)alternate++;break;}
  }
  assert(result,name+' '+O);
  minLeft=min(minLeft,result.left);maxFilled=max(maxFilled,result.biggest);
  maxPlain=max(maxPlain,result.plain);minSlack=min(minSlack,result.slack);
 }
 assert(maxFilled<=36n && maxPlain<=6n);
 cases.push([name,maxO,minLeft,maxFilled,maxPlain,minSlack,alternate].map(String));
}
assert.equal(cases.reduce((n,row)=>n+BigInt(row[1]),0n),8492n);
console.log(cases.map(row=>row.join('\t')).join('\n'));
