// Exact scalar overflow menu at a>=161 and b<1000. Run with node.
// Loops test integer costs and constant physical branch types only, no tensor/owner/format scan.
// Each permitted cost monotone-reduces to its first width lower bound; the t4 inverse is a binary threshold.
import assert from 'node:assert/strict';
const TYPES = [
 // name, class, degree, upper O coefficient numerator/denominator, additive cap,
 // b_min, required b parity (-1 arbitrary), actual M minus floor(b/2).
 ['early-d1',1n,13n,1126n,1000n,0n,161n,-1n,0n],
 ['even-t3-d3',3n,16n,2376n,1000n,0n,161n,0n,1n],
 ['odd-t3-d3',3n,23n,1n,1n,1n,321n,1n,2n],
 ['even-t456-d3',3n,14n,2n,1n,0n,161n,0n,1n],
 ['odd-t456-d1',1n,14n,1n,2n,4n,161n,1n,0n],
 ['odd-t456-d3',3n,17n,3n,2n,0n,161n,1n,2n],
];
const min=(x,y)=>x<y?x:y, max=(x,y)=>x>y?x:y;
const ceil=(x,y)=>(x+y-1n)/y, pc=(d,p)=>p*(p-d-1n);
const cases=[],fail=[];let tested=0n;const subs={}; const DP=new Map(); function minP(d,N){const key=String(d);let x=DP.get(key)??[{cost:0n,p:0n}];for(let j=BigInt(x.length);j<=N;j++){let v={cost:x[Number(j-1n)].cost+d+2n,p:0n};for(let p=d+2n;pc(d,p)<=j;p++){let w={cost:x[Number(j-pc(d,p))].cost+p,p};if(w.cost<v.cost)v=w;}x.push(v);}DP.set(key,x);return x;}
for(const [name,d,D,num,den,add,base,parity,offset] of TYPES){
 const last=parity===0n?998n:999n;
 const maxO=num*last/den+add;
 let minLeft=999n,maxFilled=0n,maxPlain=0n,minSlack=999999n,alternate=0n;
 for(let O=1n;O<=maxO;O++){
  for(const sub of (name==="even-t3-d3"?[0,1,2,3,4]:name==="even-t456-d3"||name==="odd-t456-d3"?[0,1]:[0])){
  let B=max(name==="even-t3-d3"?(sub===2?322n:(sub===1||sub===4)?216n:base):name==="even-t456-d3"&&sub===1?242n:base,ceil((O-add)*den,num));
  if(name==="even-t3-d3"){
   if(O<375n)continue;
   if(sub===2)B=max(B,ceil(4n*O,5n));
   if(sub===0||sub===1)B=max(B,ceil(O+7n,2n));
  }
  if(name==="even-t456-d3"){
   let t4=max(B,max(ceil(2n*O+10n,4n),ceil(2n*(161n*249377n-5n*100000n-O*100000n),100000n)));
   if(t4%2n)t4++;
   let lo=t4/2n, hi=max(lo,last/2n+1n);
   while(lo<hi){const mid=(lo+hi)/2n,b=2n*mid; if(317n+161n*b/(161n+b)-b/2n>O)lo=mid+1n;else hi=mid;}
   t4=2n*lo;
   const t5=ceil(8n*(O+3n),13n);
   B=max(B,sub===1?t4:min(t4,t5));
  }
  if(name==="odd-t456-d3"){
   const t4=max(ceil(2n*O+9n,3n),635n-2n*O);
   const t56=ceil(8n*(O+3n),9n);
   B=max(B,min(t4,t56));
   if(sub===0) B=max(B,O+5n);
  }
  if(parity>=0n && B%2n!==parity) B++;
  const stride=parity>=0n?2n:1n;
  if(B>last || (name==="odd-t456-d3"&&sub===1&&B>O+4n))continue;
  assert(B>=base && B<=last && O*den<=num*B+add*den);
  const S=d*(B/2n+offset)+O;
  let DD=D;
  if(name==='even-t3-d3') {const nb=1000n*S/(1031n*B); DD=sub===2?16n:sub>=3?nb+nb/(sub===3?4n:2n)+5n:nb+2n*(nb/(sub===0?4n:2n))+8n;}
  if(name==='odd-t3-d3')DD=11n;if(name==='odd-t456-d3')DD=sub===0?11n:10n;
  if(name==='even-t456-d3') DD=sub===0?10n:12n;
  tested++;subs[name+' / '+sub]=(subs[name+' / '+sub]??0)+1;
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
   if(pFirst>=d+2n)fill(pFirst,2n); let dp=null; if(pFirst===0n)dp=minP(d,cost); if(dp) {let e=0n;while(cost>0n){const z=dp[Number(cost)];if(z.p>0n)fill(z.p,1n);else {cost--;e++;}} cost=e;}
   let p=d+2n;
   while(pc(d,p)<=cost)p++;
   for(--p;p>=d+2n;p--){const n=cost/pc(d,p);if(n>0n)fill(p,n);}
   const leftoverCost=cost;
   left-=(d+2n)*leftoverCost;
   if(leftoverCost>0n)biggest=max(biggest,d+2n);
   for(const x of d===3n?[2n,4n,4n,6n]:[2n,2n])size(x,leftoverCost);
   cost-=leftoverCost; assert.equal(cost,0n);
   if(left<(DD-1n)*(d+2n))return null;
   if(left*(6n-(d+1n))<6n*(DD+d-1n))return null; // monotone plain length
   const nPlain=(left-DD+1n)/(d+1n);
   if(nPlain<1n || ceil(left,nPlain)>6n)return null;
   let rem=d*left,filled=0n,slack=999999n;
   for(const [s,n] of [...stars.entries()].sort(([x],[y])=>x<y?-1:x>y?1:0)){
    if(rem+s<=DD*(s-1n))return null;
    slack=min(slack,rem+s-DD*(s-1n)); rem+=n*s; filled+=n*s;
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
  if(!result)result=trial(0n);
  if(!result){fail.push([name,B,O,sub,DD].map(String));continue;}
  minLeft=min(minLeft,result.left);maxFilled=max(maxFilled,result.biggest);
  maxPlain=max(maxPlain,result.plain);minSlack=min(minSlack,result.slack);
  }
 }
 assert(maxFilled<=36n && maxPlain<=6n);
 cases.push([name,maxO,minLeft,maxFilled,maxPlain,minSlack,alternate].map(String));
}

assert.equal(tested,17038n);
assert.deepEqual(fail,[]);
console.log(JSON.stringify({tested:String(tested),subs,failed:fail.length}));
console.log(cases.map(row=>row.join('\t')).join('\n'));
