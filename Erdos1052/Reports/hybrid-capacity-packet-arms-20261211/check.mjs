function verify(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 const F=(a,b=1n)=>{assert(b>0n,"den");const g=gcd(a,b);return[a/g,b/g]};
 const plus=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const neg=a=>[-a[0],a[1]],minus=(a,b)=>plus(a,neg(b));
 const times=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
 const div=(a,b)=>{assert(b[0]>0n,"positive divisor");return F(a[0]*b[1],a[1]*b[0])};
 const abs=a=>a[0]<0n?neg(a):a;
 const eq=(a,b)=>a[0]*b[1]===b[0]*a[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const sum=xs=>xs.reduce(plus,F(0n)),prod=xs=>xs.reduce(times,F(1n));
 const factor=n=>{let out=[];for(let p=2;p*p<=n;p++)if(n%p===0){let e=0;while(n%p===0){n/=p;e++}out.push([p,e])}if(n>1)out.push([n,1]);return out};
 const mu=n=>{let a=factor(n);return a.some(([p,e])=>e>1)?0:(a.length%2?-1:1)};
 const phi=n=>factor(n).reduce((a,[p])=>a/p*(p-1),n);
 const prime=n=>n>=2&&factor(n).length===1&&factor(n)[0][1]===1;
 const bi=x=>BigInt(x),iprod=xs=>xs.reduce((a,b)=>a*b,1n);
 const divisors=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
 let sieve=0,weights=0,crt=0,comparisons=0,smooth=0,capacity=0,packets=0,cores=0,signatures=0;
 for(const D of [2,6,10,30,42,210,330,2310,30030,510510]){
  const nu=p=>D%p===0?1:2;
  const f=d=>prod(factor(d).map(([p])=>F(bi(p),bi(nu(p)))));
  const g=d=>prod(factor(d).map(([p])=>F(bi(nu(p)),bi(p-nu(p)))));
  for(let z=2;z<=16;z++){
   const ds=Array.from({length:z},(_,i)=>i+1).filter(d=>mu(d)!==0);
   const G=sum(ds.map(g)),lambda=new Map();
   for(const d of ds){const S=sum(ds.filter(s=>s*d<=z&&gcd(bi(s),bi(d))===1n).map(g));
    const l=times(F(bi(mu(d))),div(times(times(f(d),g(d)),S),G));lambda.set(d,l);assert(le(abs(l),F(1n)),"lambda");weights++}
   assert(eq(lambda.get(1),F(1n)),"lambda1");
   let main=F(0n);
   for(const d of ds)for(const e of ds){const l=d*e/Number(gcd(bi(d),bi(e)));main=plus(main,div(times(lambda.get(d),lambda.get(e)),f(l)));crt++}
   assert(eq(main,div(F(1n),G)),"Selberg square");
   for(const q of ds){let s=sum(ds.filter(d=>d%q===0).map(d=>div(lambda.get(d),f(d))));
    assert(eq(s,div(times(F(bi(mu(q))),g(q)),G)),"mobius inverse");}
   const y=57;let actual=F(0n),survivors=0;
   for(let q=1;q<=y;q++){const v=ds.filter(d=>gcd(bi(d),bi(q)*(bi(D)*bi(q)-1n))===bi(d));
    const w=sum(v.map(d=>lambda.get(d)));actual=plus(actual,times(w,w));if(factor(q).every(([p])=>p>z)&&factor(D*q-1).every(([p])=>p>z))survivors++}
   assert(le(F(bi(survivors)),actual),"majorant");
   assert(le(abs(minus(actual,times(F(bi(y)),main))),F(bi(z)**4n)),"CRT error");
   sieve++;
  }
  for(const w of [2,3,5,7,11,17,23,41]){const ps=Array.from({length:w-1},(_,i)=>i+2).filter(prime);const W=prod(factor(D).filter(([p])=>p>2).map(([p])=>F(bi(p),bi(p-1))));
   const lhs=prod(ps.map(p=>F(bi(p),bi(p-nu(p))))),P=prod(ps.map(p=>F(bi(p),bi(p-1))));
   assert(le(div(times(P,P),times(F(2n),W)),lhs),"weighted Euler product");comparisons++}
 }
 const qs=[3,5,7,11,13,17,19];
 for(let mask=0;mask<128;mask++){
  const arr=qs.filter((p,i)=>mask&(1<<i)),t=sum(arr.map(q=>F(1n,bi(q-1)))),E=Array.from({length:arr.length+1},()=>F(0n));E[0]=F(1n);
  for(const q of arr)for(let j=arr.length;j>=1;j--)E[j]=plus(E[j],times(E[j-1],F(1n,bi(q-1))));
  let pow=F(1n),fac=1n;for(let j=0;j<=arr.length;j++){if(j){pow=times(pow,t);fac*=bi(j)}assert(le(E[j],div(pow,F(fac))),"factorial");smooth++}
 }
 const local=[];
 for(let mask=1;mask<128;mask++){const ps=qs.filter((p,i)=>mask&(1<<i));if(ps.length>3)continue;for(let h=1;h<=5;h++){const s=2**h*ps.reduce((a,b)=>a*b,1)-1;if(prime(s))local.push({s,ps})}}
 assert(new Set(local.map(x=>x.s)).size===local.length,"unique leaves");
 for(let mask=0;mask<128;mask++){const G=qs.filter((q,i)=>mask&(1<<i)),N=new Map(G.map(q=>[q,local.filter(x=>x.ps.includes(q)).length]));
  for(const B of [2,5,11])for(let k=1;k<=3;k++){
   const r=k+1,good=G.filter(q=>q>B),selected=local.filter(x=>x.ps.filter(q=>good.includes(q)).length>=r);
   const mass=sum(selected.map(x=>F(1n,bi(x.s-1)))),M=sum(G.map(q=>F(bi(N.get(q)),bi(q)**bi(k))));
   const rhs=sum(good.map(q=>F(bi(N.get(q)),bi(r)*bi(q)**bi(r))));
   assert(le(mass,rhs)&&le(rhs,div(M,F(bi(r*B)))),"hybrid capacity");capacity++;
  }
 }
 const cyclo=(b,d)=>{let x=F(1n);for(const t of divisors(d)){const u=mu(d/t);if(!u)continue;const p=2n**bi(b*t)+1n;x=u===1?times(x,F(p)):div(x,F(p))}assert(x[1]===1n,"cyclotomic integer");return x[0]};
 for(const b of [1,4,8,16])for(let d=1;d<=105;d+=2){
  const ps=factor(d).map(([p])=>p),R=ps.reduce((a,b)=>a*b,1),m=b*d/R,Q=cyclo(b,d),f=F(Q,2n**bi(b*phi(d)));
  assert(Q===cyclo(m,R),"mobius radical normalization");assert(Q>1n&&Q%5n!==0n&&le(F(1n,3n),f)&&le(f,F(3n)),"source and norm");
  assert(le(abs(minus(f,F(1n))),F(4n,2n**bi(m))),"large m");packets++;
  let R0=1;
  for(let i=0;i<ps.length;i++){
   const Q0=cyclo(m,R0),g=F(Q0,2n**bi(m*phi(R0))),gp=(ps.length-i)%2?div(F(1n),g):g,q=ps[i];
   assert(Q0>1n&&Q0%5n!==0n&&(2n**bi(b*d)+1n)%(Q*Q0)===0n,"proper factor exclusion");
   assert(le(abs(minus(div(f,gp),F(1n))),F(4n,2n**bi(m*q))),"prefix normalization");
   for(let c=1;c<=4;c++)for(let j=-15;j<=3;j++){
    const T=j>=0?F(2n**bi(j)*5n**bi(c)):F(5n**bi(c),2n**bi(-j));
    if(!le(F(1n,3n),T)||!le(T,F(6n)))continue;
    const U=div(T,gp),actual=div(T,f);assert(!eq(U,F(1n)),"non-smooth core");
    assert(le(abs(minus(actual,U)),F(1000n,2n**bi(m*q))),"rational target approximation");signatures++;
   }
   R0*=q;cores++;
  }
 }
 return {selbergProfiles:sieve,selbergWeights:weights,selbergMainPairs:crt,weightedEulerComparisons:comparisons,smoothFactorial:smooth,localPrimeLeaves:local.length,capacityProfiles:capacity,cyclotomicPackets:packets,properCores:cores,signatureApproximations:signatures};
}
console.log(JSON.stringify(verify()));
