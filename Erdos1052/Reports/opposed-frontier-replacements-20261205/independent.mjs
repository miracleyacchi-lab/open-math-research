function independent(){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a},Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]},mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-a[1]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-a[1]*b[0],pow=(a,b)=>BigInt(a)**BigInt(b),bit=x=>x.toString(2).length,ck=(x,m)=>{if(!x)throw Error(m)};
 const counts={anchorCases:0,primePaths:0,pureWordPairs:0,anchorThreePairs:0,nonthreePairs:0,properReplacementPairs:0,firstGapChecks:0,arbitraryTailGapChecks:0,closedCutoffChecks:0,boundedChargeCutoffChecks:0,oppositeMinArithmetic:0,cancellationArithmetic:0};
 const limit=2000000,S=new Uint8Array(limit+1);S.fill(1,2);for(let i=2;i*i<=limit;i++)if(S[i])for(let j=i*i;j<=limit;j+=i)S[j]=0;
 function paths(b){
  let out=[];
  function rec(a,h,p,A,F){
   out.push({a,h,p,A,F});
   if(a.length>=4)return;
   for(let v=1;v<=7;v++){let q=p*2**v-1;if(q>limit||q===5||!S[q])continue;rec(a.concat(q),h.concat(v),q,A*pow(2,v),mul(F,Q(q+1,q)))}
  }rec([],[],b,1n,Q(1));return out;
 }
 for(let b=3;b<=250;b+=2)if(b!==5&&S[b]){
  const L=paths(b);counts.anchorCases++;counts.primePaths+=L.length;
  // Exhaust every pair of finite pure words with a common anchor; remove
  // their actual common initial path before comparing.
  for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){
   const x=L[i],y=L[j];let k=0;while(k<Math.min(x.a.length,y.a.length)&&x.a[k]===y.a[k])k++;
   const X=x.a.slice(k),Y=y.a.slice(k);
   if(!X.length&&!Y.length)continue;
   let F=a=>a.reduce((s,v)=>mul(s,Q(v+1,v)),Q(1)),u=F(X),v=F(Y);
   if(!X.length||!Y.length){let p=BigInt((X.length?X:Y)[0]);ck(cmp(X.length?u:v,add(Q(1),Q(1,p)))>=0n,"empty gap")}
   else{
    counts.properReplacementPairs++;
    let anchor=k?x.a[k-1]:b,p=BigInt(Math.min(X[0],Y[0])),q=BigInt(Math.max(X[0],Y[0])),early=X[0]<Y[0]?u:v,late=X[0]<Y[0]?v:u,c=anchor===3?4n:2n;
    if(anchor===3){counts.anchorThreePairs++;ck(q>=2n*p+1n,"3 ratio")}
    else{counts.nonthreePairs++;ck(q>=4n*p+3n,"ordinary ratio")}
    ck(cmp(div(early,late),add(Q(1),Q(1,c*p)))>=0n,"paired prime-word gap");counts.firstGapChecks++;
   }
   counts.pureWordPairs++;
  }
 }
 // The path-envelope comparison is independent of the later multipliers.
 // These are exact positive odd-integer recurrence models, not prime forests.
 let seed=105220261205n;const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
 for(let i=0;i<10000;i++){
   let p=BigInt(3+2*rnd(3000)),c=rnd(2)?2n:4n,q=c===2n?4n*p+3n+2n*BigInt(rnd(300)):2n*p+1n+2n*BigInt(rnd(300));
   let x=q,v=Q(q+1n,q),m=c===4n?4n:2n;
   for(let j=0;j<1+rnd(10);j++){let a=m+2n*BigInt(rnd(6));x=a*x-1n;v=mul(v,Q(x+1n,x));m=2n}
   ck(cmp(div(Q(p+1n,p),v),add(Q(1),Q(1,c*p)))>=0n,"arbitrary tail gap");counts.arbitraryTailGapChecks++;
 }
 function U(M){
  let w=0,t=1n,z=Q(0);while(t<=2n*M){let H=bit(2n*M/t)-1;z=add(z,add(Q(2n*BigInt(H),M),Q(4,pow(2,H)*t)));t*=5n;w++}return add(z,Q(5,t));
 }
 for(let i=0;i<3000;i++){
  let b=2+rnd(128),p=pow(2,b-1)+BigInt(rnd(10000))%pow(2,b-1),K=1+rnd(400),m=b+2*bit(BigInt(b+1))+16,M=pow(2,m);
  ck(cmp(mul(Q(2),U(M)),Q(1,64n*p))<0n,"closed universal threshold");counts.closedCutoffChecks++;
  let t=b+K+10,l=bit(BigInt(t)),m2=b+l+12,M2=pow(2,m2);
  // pi(m2) <= m2: no prime table or analytic approximation needed.
  ck(4n*BigInt(m2+K+2)*64n*p<M2,"closed bounded-charge threshold");counts.boundedChargeCutoffChecks++;
  let E=pow(2,6+rnd(80)),p0=3n+2n*BigInt(rnd(10000));
  if(p0<=E/2n){let lo=div(sub(Q(1,p0),Q(1,E)),add(Q(1),Q(1,E)));ck(cmp(lo,Q(1,3n*p0))>=0n,"two-sided min mass");counts.oppositeMinArithmetic++}
  for(let c of [1n,2n,4n]){
   let co=c===4n?5n:3n,r=(E+1n)/co;
   if(r<3n)continue;let eps=div(sub(Q(1,c*r),Q(1,E)),add(Q(1),Q(1,E)));
   ck(cmp(eps,Q(1,64n*r))>=0n,"unified opposing gap");counts.cancellationArithmetic++;
  }
 }
 return {status:"PASS",counts,scope:"Independent exhaustive finite pure-prime-word pairs with anchors <=250, exact arbitrary later-multiplier controls, and integer/rational verification of explicit tail thresholds. No exact H2 pair is claimed."};
}
console.log(JSON.stringify(independent(),null,2));
