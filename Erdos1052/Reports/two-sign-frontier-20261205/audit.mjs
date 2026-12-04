function audit(){
 const C={syntheticForests:0,mixedCuts:0,positiveCuts:0,negativeCuts:0,protectedCuts:0,refinedSignNorms:0,improvedCharges:0,dyadicCoefficientChecks:0,dyadicMinimumParityChecks:0,dyadicPairPrecisionChecks:0,cumulativeCongruences:0,binaryLocalClosures:0,binaryLocalRejected:0,binaryPacketCuts:0,binaryRankChecks:0,binarySingleCutChecks:0,doublingRunChecks:0,fiveLocalClosures:0,fivePacketCuts:0,fiveSingleCutChecks:0,fiveStrictBudgetChecks:0,constructedProtectedRoots:0,signedCoreExposureSteps:0,signedCoreBounds:0,coreSizeImprovements:0,rootParityChecks:0,evenRootChargeChecks:0,initialChildChecks:0,highHExposureSteps:0,unitHExposureSteps:0};
 let state=105220261205n;
 const rnd=n=>{state=(1664525n*state+1013904223n)%4294967296n;return Number((state>>7n)%BigInt(n))};
 const pow=(a,b)=>BigInt(a)**BigInt(b),abs=x=>x<0n?-x:x,prod=a=>a.reduce((x,y)=>x*y,1n),sum=a=>a.reduce((x,y)=>x+y,0),mod=(x,m)=>(x%m+m)%m,ck=(x,m)=>{if(!x)throw Error(m)};
 function val(x,b){x=abs(x);ck(x!==0n,"zero valuation");let v=0;while(x%BigInt(b)===0n){x/=BigInt(b);v++}return v}
 function ell(x){return x.toString(2).length-1}
 function make(pa,h,w){
  const N=pa.length,ch=Array.from({length:N},()=>[]),roots=[],p=[],s2=[],s5=[];
  for(let i=0;i<N;i++){let j=pa[i];if(j<0)roots.push(i);else ch[j].push(i);s2[i]=j<0?0:s2[j]+h[j];s5[i]=j<0?0:s5[j]+w[j]}
  for(let i=N-1;i>=0;i--){p[i]=pow(2,h[i])*pow(5,w[i])*prod(ch[i].map(c=>p[c]))-1n;ck(p[i]>1n&&p[i]%2n===1n,"positive odd label")}
  return {N,pa,h,w,ch,roots,p,s2,s5};
 }
 function sign(p,b){return val(p-1n,b)>=val(p+1n,b)?1:-1}
 function cuts(f,A,sg,poly=false){
  let U=new Set();const hide=i=>{U.add(i);for(let j of f.ch[i])hide(j)};
  for(let a of A)hide(a);
  const V=Array.from({length:f.N},(_,i)=>i).filter(i=>!U.has(i)),as=new Map(A.map((a,i)=>[a,i])),z=[];
  for(let i=f.N-1;i>=0;i--){if(as.has(i))z[i]=BigInt(sg[as.get(i)]);else if(!U.has(i))z[i]=pow(2,f.h[i])*pow(5,f.w[i])*prod(f.ch[i].map(j=>z[j]))-1n}
  const R=prod(f.roots.map(i=>z[i])),H=sum(V.map(i=>f.h[i])),W=sum(V.map(i=>f.w[i])),HU=sum([...U].map(i=>f.h[i])),WU=sum([...U].map(i=>f.w[i]));
  const nu=V.filter(i=>z[i]<0n&&!f.ch[i].some(j=>!U.has(j)&&z[j]<0n)).length,neg=sg.filter(s=>s<0).length;
  ck(nu<=neg&&nu<=A.length,"negative path count");
  ck(R!==0n&&(R<0n)===(neg%2===1),"mixed sign");ck(abs(R)<=pow(2,H+nu)*pow(5,W),"mixed norm");C.refinedSignNorms++;
  if(nu<A.length)C.improvedCharges++;
  if(neg===0)C.positiveCuts++;else if(neg===A.length)C.negativeCuts++;else C.mixedCuts++;
  const protectedThree=V.some(i=>f.p[i]===3n&&f.ch[i].length===0);
  if(protectedThree){ck(4n*abs(R)<=3n*pow(2,H+nu)*pow(5,W)&&abs(R)>1n,"protected three");C.protectedCuts++}
  const P=prod(f.roots.map(i=>f.p[i]));
  for(const beta of [2,5])if(A.length){
    let T=Math.min(...A.map((i,k)=>(beta===2?f.s2[i]:f.s5[i])+val(f.p[i]-BigInt(sg[k]),beta)));
    ck(mod(P-R,pow(beta,T))===0n,"cumulative mixed congruence");C.cumulativeCongruences++;
  }
  if(poly&&A.length<=8){
   const a=[];
   function mul(x,y){let z=new Map();for(let [i,u] of x)for(let [j,v] of y){ck((i&j)===0,"disjoint variables");z.set(i|j,(z.get(i|j)||0n)+u*v)}return z}
   for(let i=f.N-1;i>=0;i--){
    if(as.has(i))a[i]=new Map([[0,BigInt(sg[as.get(i)])],[1<<as.get(i),1n]]);
    else if(!U.has(i)){let b=new Map([[0,pow(2,f.h[i])*pow(5,f.w[i])]]);for(let j of f.ch[i])b=mul(b,a[j]);b.set(0,b.get(0)-1n);a[i]=b}
   }
   let b=new Map([[0,1n]]);for(let i of f.roots)b=mul(b,a[i]);
   ck(b.size===2**A.length&&b.get(0)===R,"all coefficients");
   let total=0n,linear=0n,pair=Infinity;
   for(let [mask,coef] of b){
    let anc=new Set(),t=coef,d=0,r=0;
    for(let i=0;i<A.length;i++)if(mask&(1<<i)){let j=A[i];d+=val(f.p[j]-BigInt(sg[i]),2);t*=f.p[j]-BigInt(sg[i]);r++;for(let v=f.pa[j];v>=0;v=f.pa[v])anc.add(v)}
    let h=sum([...anc].map(i=>f.h[i]));ck(coef!==0n&&val(coef,2)===h&&val(t,2)===h+d,"exact coefficients");C.dyadicCoefficientChecks++;
    if(r===1)linear+=t;if(r===2)pair=Math.min(pair,h+d);total+=t;
   }
   ck(total===P,"exact expanded evaluation");
   if(A.length){let ts=A.map((i,k)=>f.s2[i]+val(f.p[i]-BigInt(sg[k]),2)),d=Math.min(...ts),m=ts.filter(t=>t===d).length;ck(mod(P-R-pow(2,d)*BigInt(m),pow(2,d+1))===0n,"minimum parity");C.dyadicMinimumParityChecks++}
   if(Number.isFinite(pair)){ck(mod(P-R-linear,pow(2,pair))===0n,"pair precision");C.dyadicPairPrecisionChecks++}
  }
  return {R,V,U,H,W,HU,WU,nu,neg,protectedThree};
 }
 for(let it=0;it<520;it++){
   let N=2+rnd(9),pa=[],h=[],w=[];
   for(let i=0;i<N;i++){pa.push(i===0||rnd(5)===0?-1:rnd(i));h.push(1+rnd(6));w.push(rnd(3))}
   const parents=new Set(pa.filter(x=>x>=0));for(let i=0;i<N;i++)if(!parents.has(i)&&h[i]===1&&w[i]===0)h[i]=2;
   const f=make(pa,h,w);C.syntheticForests++;
   for(let j=0;j<4;j++){let A=[];const walk=i=>{if(rnd(3)===0){A.push(i);return}for(let v of f.ch[i])walk(v)};for(let r of f.roots)walk(r);let sg=A.map(v=>j===0?1:j===1?-1:j===2?sign(f.p[v],2):sign(f.p[v],5));cuts(f,A,sg,true)}
 }
 function fac(n){let a=[];for(let d=2n;d*d<=n;d+=d===2n?1n:2n)while(n%d===0n){a.push(d);n/=d}if(n>1n)a.push(n);return a}
 function closure(beta,n){
   const Q=pow(beta,n)+1n,other=7-beta;let x=Q,b=0;
   while(x%BigInt(other)===0n){x/=BigInt(other);b++}
   let pa=[],h=[],w=[],seen=new Set(),ok=true;
   function add(p,parent){if(p===2n||p===5n||seen.has(String(p))){ok=false;return}seen.add(String(p));let H=val(p+1n,2),W=val(p+1n,5),i=pa.length;pa.push(parent);h.push(H);w.push(W);for(let v of fac((p+1n)/pow(2,H)/pow(5,W)))add(v,i)}
   for(let p of fac(x))add(p,-1);
   if(!ok||pa.length===0)return null;
   let f=make(pa,h,w);ck(prod(f.roots.map(i=>f.p[i]))===x,"actual source factors");
   return {f,Q,b,fn:prod(f.p.map(x=>x+1n)),fd:prod(f.p)};
 }
 function first(f,T,beta,protectedSet){
   let A=[],sg=[];
   const walk=i=>{let s=sign(f.p[i],beta),t=(beta===2?f.s2[i]:f.s5[i])+val(f.p[i]-BigInt(s),beta);if(!protectedSet.has(i)&&t>=T){A.push(i);sg.push(s);return}for(let c of f.ch[i])walk(c)};
   for(let r of f.roots)walk(r);return {A,sg};
 }
 for(let n=7;n<=30;n++){
   let o=closure(2,n);if(!o||160n*o.fn>=313n*o.fd){C.binaryLocalRejected++;continue}C.binaryLocalClosures++;
   let {f,b}=o,W=b+sum(f.w),H=sum(f.h),protectedSet=new Set(),T0=b?7:4;
   ck(n===H+ell(pow(5,W)),"normalized source");
   if(!b){let v=f.p.findIndex(p=>p===3n);ck(v>=0,"three exists");for(let i=v;i>=0;i=f.pa[i])protectedSet.add(i)}
   function verify(A,sg,T){
    let r=cuts(f,A,sg),R=pow(5,b)*r.R;ck(mod(R-1n,pow(2,T))===0n&&R!==1n,"binary nondegenerate");
    ck(T+r.HU-r.nu+ell(pow(5,r.WU))<=n,"binary signed budget");C.binaryPacketCuts++;
    let D=sum(A.map((i,k)=>val(f.p[i]-BigInt(sg[k]),2)));
    ck(T+D-r.neg<=n,"rank on distances");C.binaryRankChecks++;
    return r;
   }
   for(let T=T0;T<=n;T++){let {A,sg}=first(f,T,2,protectedSet);verify(A,sg,T)}
   for(let i=0;i<f.N;i++)if(!protectedSet.has(i)){
     let s=sign(f.p[i],2),d=val(f.p[i]-BigInt(s),2),T=f.s2[i]+d;
     if(T<T0)continue;ck(T<=n,"single precision <= n");
     let r=verify([i],[s],T),HI=H-f.s2[i]-r.HU;
     ck(d<=HI+r.nu+ell(pow(5,W))-ell(pow(5,r.WU)),"off-path bound");C.binarySingleCutChecks++;
     if(s===1){let v=i,l=0;while(f.h[v]===1&&f.w[v]===0&&f.ch[v].length===1){l++;v=f.ch[v][0]}
      if(l){ck(d>=l+1&&l+1<=HI+ell(pow(5,W))-ell(pow(5,r.WU)),"doubling run");C.doublingRunChecks++}}
   }
 }
 for(let e=1;e<=13;e++){
   let o=closure(5,e);if(!o||o.b!==1)continue;
   let f=o.f,W=sum(f.w),H=sum(f.h),X=e-W;if(X<=0||pow(2,H)>=pow(5,X))continue;
   C.fiveLocalClosures++;
   function verify(A,sg,T){
     let r=cuts(f,A,sg),R=2n*r.R,L=r.HU-r.nu;
     ck(mod(R-1n,pow(5,T))===0n,"five signed precision");
     ck(abs(R)*pow(2,L)*pow(5,r.WU)<2n*pow(5,e),"five norm");
     if(R>0n)ck(pow(5,T+r.WU)*pow(2,L)<2n*pow(5,e),"positive weighted budget");
     else ck(7n*pow(5,T+r.WU)*pow(2,L)<5n*pow(5,e),"negative weighted budget");
     if(L>0||r.neg%2===1){ck(T+r.WU<=e-1,"strict five");C.fiveStrictBudgetChecks++}
     C.fivePacketCuts++;return r;
   }
   for(let T=1;T<=e;T++){let {A,sg}=first(f,T,5,new Set());verify(A,sg,T)}
   for(let i=0;i<f.N;i++){let s=sign(f.p[i],5),d=val(f.p[i]-BigInt(s),5),T=f.s5[i]+d;if(!T)continue;ck(T<=e,"five precision");let r=verify([i],[s],T);
     if(s===1){let WI=W-f.s5[i]-r.WU;ck(pow(5,d)*pow(2,r.HU)<pow(5,X+WI)*2n,"five positive off-path");C.fiveSingleCutChecks++}}
 }
 // Complete integer tree fixtures with protected leaf 3 and prescribed high precision.
 // These are relaxed integer row identities, NOT prime-source solutions.
 function protectedTree(K,w0){
   let pa=[-1,0,0],h=[1,2,K+4],w=[w0,0,0],J=3n*pow(5,w0)*(pow(2,K+4)-1n);
   for(let t=2;t<=K-2;t++)if(mod(J-1n,pow(2,t+1))!==0n){
     let p=0,j=t-1;
     for(let i=0;i<j;i++){pa.push(p);h.push(1);w.push(0);p=pa.length-1}
     let E=K+5+t;pa.push(p);h.push(E);w.push(0);J*=1n+pow(2,j)*(pow(2,E)-2n);
   }
   const f=make(pa,h,w);ck(mod(f.p[0]-1n,pow(2,K))===0n&&f.p[1]===3n,"protected precision");
   return f;
 }
 for(let K=4;K<=32;K++)for(let w0=0;w0<=4;w0++){
   const f=protectedTree(K,w0);C.constructedProtectedRoots++;
   const D=val(3n*pow(5,w0)+1n,2),children=f.ch[0].filter(i=>i!==1),ds=children.map(i=>Math.max(val(f.p[i]-1n,2),val(f.p[i]+1n,2)));
   ck(ds.filter(d=>d===2).length%2===(w0%2===0?1:0),"exact direct parity");C.rootParityChecks++;
   if(w0%2===0)C.evenRootChargeChecks++;
   if(D<K-1){ck(Math.min(...ds)<=D,"initial child bound");C.initialChildChecks++}
   let protectedSet=new Set([0,1]),{A,sg}=first(f,K,2,protectedSet),r=cuts(f,A,sg),V=new Set(r.V);
   let aa=[...V].filter(i=>i>1&&f.h[i]===1).length,bb=[...V].filter(i=>i>1&&f.h[i]>=2).length,y=ell(pow(5,sum(f.w)));
   ck(BigInt(K)<=BigInt(y+4+2*aa)*pow(2,bb),"refined core bound");C.signedCoreBounds++;
   let old=first(f,K,2,protectedSet); // compare with first crossing using own h, always -1
   let oldA=[];const walk=i=>{if(!protectedSet.has(i)&&f.s2[i]+f.h[i]>=K){oldA.push(i);return}for(let c of f.ch[i])walk(c)};walk(0);
   let oldV=cuts(f,oldA,oldA.map(()=>-1)).V;ck(r.V.length<=oldV.length,"core smaller");if(r.V.length<oldV.length)C.coreSizeImprovements++;
   let core=new Set([0,1]),a=0,b=0;
   for(;;){
     let A=[];for(let i of core)for(let j of f.ch[i])if(!core.has(j))A.push(j);
     let sg=A.map(i=>sign(f.p[i],2)),x=cuts(f,A,sg),G=x.H+core.size+y-1;
     ck(BigInt(G)<=BigInt(y+4+2*a)*pow(2,b),"potential mixed growth");
     if(K<=G)break;
     ck(x.R!==1n&&A.length>0,"protected frontier");
     let t=A.map((i,k)=>f.s2[i]+val(f.p[i]-BigInt(sg[k]),2)),j=t.indexOf(Math.min(...t)),v=A[j];
     ck(t[j]<=val(x.R-1n,2)&&t[j]<K&&V.has(v),"forced exposure");
     core.add(v);if(f.h[v]===1){a++;C.unitHExposureSteps++}else{b++;C.highHExposureSteps++}C.signedCoreExposureSteps++;
   }
 }
 return {status:"PASS",counts:C,scope:"Exact BigInt regressions of mixed unit cut signs, dyadic coefficient valuations, small genuine local source closures, and high-precision protected-root integer trees. Integer fixtures are not necessarily prime, disjoint, or actual E/H2 solutions. Finite regressions do not prove the general theorem."};
}
console.log(JSON.stringify(audit(),null,2));
