function independent(){
 const counts={binarySources:0,binaryRejected:0,binaryAllSignedCuts:0,binaryPrecisions:0,binaryLowPrecision:0,binaryRank:0,binarySingleCut:0,binaryPositiveSingle:0,binaryDoublingRuns:0,fiveSources:0,fiveAllSignedCuts:0,fivePrecisions:0,fiveStrict:0,fiveSinglePositive:0,unitNormThree:0,smallExceptionalCase:0,genuineProtectedTrees:0,genuineEvenRootCharge:0,genuineMixedHeight2:0,genuineInternalHeight1:0,genuinePureInternalHeight1:0,constructedMixedRoots:0,highHeightSteps:0,unitHeightSteps:0,coreBound:0,strictCoreReduction:0,syntheticNormThree:0};
 const pow=(b,e)=>BigInt(b)**BigInt(e),abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,prod=a=>a.reduce((s,x)=>s*x,1n),sum=a=>a.reduce((s,x)=>s+x,0),ck=(a,m)=>{if(!a)throw Error(m)};
 const val=(x,b)=>{x=abs(x);ck(x>0n,"valuation zero");let t=0;while(x%BigInt(b)===0n){x/=BigInt(b);t++}return t};
 const ell=x=>x.toString(2).length-1;
 function fact(x){let a=[];for(let p=2n;p*p<=x;p+=p===2n?1n:2n)while(x%p===0n){a.push(p);x/=p}if(x>1n)a.push(x);return a}
 function tree(roots){
  const p=[],pa=[],h=[],w=[],ch=[],rr=[],s2=[],s5=[],seen=new Set();let ok=true;
  function add(v,parent){if(v===2n||v===5n||seen.has(String(v))){ok=false;return}seen.add(String(v));let i=p.length,a=val(v+1n,2),b=val(v+1n,5);p.push(v);pa.push(parent);h.push(a);w.push(b);ch.push([]);s2.push(parent<0?0:s2[parent]+h[parent]);s5.push(parent<0?0:s5[parent]+w[parent]);if(parent<0)rr.push(i);else ch[parent].push(i);for(let q of fact((v+1n)/pow(2,a)/pow(5,b)))add(q,i)}
  for(let v of roots)add(v,-1);return ok?{p,pa,h,w,ch,rr,s2,s5,N:p.length}:null;
 }
 function source(beta,n){let Q=pow(beta,n)+1n,b=0,q=Q;while(q%BigInt(7-beta)===0n){q/=BigInt(7-beta);b++}let f=tree(fact(q));return f&&f.N?{f,Q,b,fn:prod(f.p.map(x=>x+1n)),fd:prod(f.p)}:null}
 function coreEval(f,V,sg){const z=[],A=[];
  for(let i=f.N-1;i>=0;i--)if(V.has(i)){let d=1n;for(let j of f.ch[i]){if(V.has(j))d*=z[j];else{d*=BigInt(sg[j]);A.push(j)}}z[i]=pow(2,f.h[i])*pow(5,f.w[i])*d-1n}
  let R=1n;for(let i of f.rr){if(V.has(i))R*=z[i];else{R*=BigInt(sg[i]);A.push(i)}}
  let nu=[...V].filter(i=>z[i]<0n&&!f.ch[i].some(j=>V.has(j)&&z[j]<0n)).length,neg=A.filter(i=>sg[i]===-1).length;
  let H=sum([...V].map(i=>f.h[i])),W=sum([...V].map(i=>f.w[i])),HU=sum(f.h)-H,WU=sum(f.w)-W;
  ck(nu<=neg&&abs(R)<=pow(2,H+nu)*pow(5,W),"independent signed norm");
  if(abs(R)===3n){ck(4n*abs(R)<=3n*pow(2,H+nu)*pow(5,W),"three-magnitude improvement");counts.unitNormThree++}
  if([...V].some(i=>f.p[i]===3n&&f.ch[i].length===0)){ck(abs(R)>1n&&4n*abs(R)<=3n*pow(2,H+nu)*pow(5,W),"visible three")}
  return {R,A,nu,neg,H,W,HU,WU};
 }
 function configs(f,protect){
  // Exhaust every finite visible rooted prefix and all signs at its boundary.
  function rec(i){let a=protect.has(i)?[]:[{V:[],A:[i]}],b=[{V:[i],A:[]}];for(let j of f.ch[i])b=b.flatMap(x=>rec(j).map(y=>({V:x.V.concat(y.V),A:x.A.concat(y.A)})));return a.concat(b)}
  let z=[{V:[],A:[]}];for(let i of f.rr)z=z.flatMap(x=>rec(i).map(y=>({V:x.V.concat(y.V),A:x.A.concat(y.A)})));
  return z;
 }
 for(let n=6;n<=30;n++){
  let o=source(2,n);if(!o||160n*o.fn>=313n*o.fd||o.f.N>18){counts.binaryRejected++;continue}
  let f=o.f,H=sum(f.h),W=sum(f.w)+o.b,P=prod(f.rr.map(i=>f.p[i]));ck(n===H+ell(pow(5,W)),"binary normalization");
  let protect=new Set();if(!o.b){let v=f.p.indexOf(3n);ck(v>=0,"protected three");while(v>=0){protect.add(v);v=f.pa[v]}}
  counts.binarySources++;
  for(let cfg of configs(f,protect)){
   for(let mask=0;mask<2**cfg.A.length;mask++){
    let sg=[];for(let j=0;j<cfg.A.length;j++)sg[cfg.A[j]]=(mask>>j&1)?-1:1;
    let V=new Set(cfg.V),r=coreEval(f,V,sg);let T=cfg.A.length?Math.min(n,...cfg.A.map(i=>f.s2[i]+val(f.p[i]-BigInt(sg[i]),2))):n;
    ck(T>=1,"dyadic precision");let R=pow(5,o.b)*r.R;
    ck(R!==1n&&mod(R-1n,pow(2,T))===0n,"binary source congruence");
    for(let t=1;t<=T;t++){
     ck(t+r.HU-r.nu+ell(pow(5,r.WU))<=n,"all precision cut budget");counts.binaryPrecisions++;if(t<(o.b?7:4))counts.binaryLowPrecision++;
     let d=sum(cfg.A.map(i=>val(f.p[i]-BigInt(sg[i]),2)));ck(t+d-r.neg<=n,"signed rank");counts.binaryRank++;
     if(o.b===1&&R===-15n&&t===4)counts.smallExceptionalCase++;
    }
    if(cfg.A.length===1){let i=cfg.A[0],d=val(f.p[i]-BigInt(sg[i]),2),t=f.s2[i]+d,HI=H-f.s2[i]-r.HU;ck(t<=n,"local precision");ck(d<=HI+r.nu+ell(pow(5,W))-ell(pow(5,r.WU)),"offpath");counts.binarySingleCut++;
     if(sg[i]===1){counts.binaryPositiveSingle++;let v=i,l=0;while(f.h[v]===1&&f.w[v]===0&&f.ch[v].length===1){l++;v=f.ch[v][0]}if(l>0){ck(d>=l+1&&l+1<=HI+ell(pow(5,W))-ell(pow(5,r.WU)),"unary doubling");counts.binaryDoublingRuns++}}
    }
    counts.binaryAllSignedCuts++;
   }
  }
 }
 for(let e=1;e<=13;e++){
  let o=source(5,e);if(!o||o.b!==1||o.f.N>18)continue;let f=o.f,W=sum(f.w),H=sum(f.h),X=e-W;
  if(X<=0||pow(2,H)>=pow(5,X))continue;counts.fiveSources++;
  for(let cfg of configs(f,new Set()))for(let mask=0;mask<2**cfg.A.length;mask++){
    let sg=[];for(let j=0;j<cfg.A.length;j++)sg[cfg.A[j]]=(mask>>j&1)?-1:1;
    let r=coreEval(f,new Set(cfg.V),sg),T=cfg.A.length?Math.min(e,...cfg.A.map(i=>f.s5[i]+val(f.p[i]-BigInt(sg[i]),5))):e;
    if(T<1)continue;
    let R=2n*r.R,D=r.HU-r.nu;ck(mod(R-1n,pow(5,T))===0n,"five precision");
    for(let t=1;t<=T;t++){
      ck(abs(R)*pow(2,D)*pow(5,r.WU)<2n*pow(5,e),"five exact bound");
      if(R>0n)ck(pow(5,t+r.WU)*pow(2,D)<2n*pow(5,e),"five weighted positive");
      else ck(7n*pow(5,t+r.WU)*pow(2,D)<5n*pow(5,e),"five weighted negative");
      if(D>0||r.neg%2){ck(t+r.WU<=e-1,"five strict");counts.fiveStrict++}counts.fivePrecisions++;
    }
    if(cfg.A.length===1&&sg[cfg.A[0]]===1){let i=cfg.A[0],d=val(f.p[i]-1n,5),WI=W-f.s5[i]-r.WU;ck(f.s5[i]+d<=e&&pow(5,d)*pow(2,r.HU)<2n*pow(5,X+WI),"five offpath");counts.fiveSinglePositive++}
    counts.fiveAllSignedCuts++;
  }
 }
 function checkParity(f,w0,K){
   const children=f.ch[0].filter(i=>f.p[i]!==3n),D=val(3n*pow(5,w0)+1n,2),d=children.map(i=>Math.max(val(f.p[i]-1n,2),val(f.p[i]+1n,2)));
   ck(d.filter(x=>x===2).length%2===(w0%2===0?1:0),"direct parity");
   if(D<K-1)ck(Math.min(...d)<=D,"direct min");
   return children.filter((_,i)=>d[i]===2);
 }
 // Genuine complete local prime trees with a unique 3 child at a root of high dyadic precision.
 // No claim these roots divide an actual binary source or extend to H2.
 const limit=60000,pr=new Uint8Array(limit+1);pr.fill(1,2);for(let i=2;i*i<=limit;i++)if(pr[i])for(let j=i*i;j<=limit;j+=i)pr[j]=0;
 for(let p=17;p<=limit;p+=16)if(pr[p]&&p%3===2){
   let f=tree([BigInt(p)]);if(!f||!f.ch[0].some(i=>f.p[i]===3n))continue;
   const w0=f.w[0],K=val(BigInt(p)-1n,2),sel=checkParity(f,w0,K);counts.genuineProtectedTrees++;
   if(w0%2===0){counts.genuineEvenRootCharge++;ck(sel.length%2===1,"nonempty odd parity");for(let i of sel){
      ck((f.h[i]+f.w[i])%2===1,"unique-three supply parity");
      if(f.h[i]===2){ck(f.w[i]%2===1,"mixed h2");counts.genuineMixedHeight2++}
      else {ck(f.h[i]===1&&f.p[i]%8n===5n&&f.ch[i].filter(j=>f.h[j]>=2).length%2===1,"internal h1");counts.genuineInternalHeight1++;if(f.w[i]===0)counts.genuinePureInternalHeight1++}
   }}
 }
 // Independent synthetic row construction: initial true small leaf 19 (h2,w1)
 // forces a high-height exposure. Append an invisible long +1-congruent chain.
 function make(K,w0,extra){
   const pa=[-1,0,0],h=[1,2,2],w=[w0,0,1],J0=3n*19n*pow(5,w0);let J=J0;
   function branch(j,H){let p=0;for(let i=0;i<j;i++){pa.push(p);h.push(1);w.push(0);p=pa.length-1}
    pa.push(p);h.push(H);w.push(0);return 1n+pow(2,j)*(pow(2,H)-2n)}
   for(let t=2;t<=K-2;t++)if(mod(J-1n,pow(2,t+1))!==0n)J*=branch(t-1,K+t+10);
   if(extra)J*=branch(K+2,2*K+15);
   const N=pa.length,ch=Array.from({length:N},()=>[]),s2=[],s5=[],p=[];
   for(let i=0;i<N;i++){if(pa[i]>=0)ch[pa[i]].push(i);s2[i]=pa[i]<0?0:s2[pa[i]]+h[pa[i]];s5[i]=pa[i]<0?0:s5[pa[i]]+w[pa[i]]}
   for(let i=N-1;i>=0;i--)p[i]=pow(2,h[i])*pow(5,w[i])*prod(ch[i].map(j=>p[j]))-1n;
   ck(mod(p[0]-1n,pow(2,K))===0n&&p[1]===3n&&p[2]===19n,"synthetic core precision");
   return {N,p,pa,h,w,ch,s2,s5,rr:[0]};
 }
 for(let K=8;K<=34;K++)for(let w0=0;w0<3;w0++){
   let f=make(K,w0,true),sg=f.p.map(p=>p%4n===1n?1:-1),y=ell(pow(5,sum(f.w))),V=new Set([0,1]),old=new Set([0,1]);
   let visit=(i,set,mixed)=>{let d=mixed?val(f.p[i]-BigInt(sg[i]),2):f.h[i];if(i>1&&f.s2[i]+d>=K)return;set.add(i);for(let j of f.ch[i])visit(j,set,mixed)};
   visit(0,V,true);visit(0,old,false);
   ck(V.size<old.size,"strict core shrink");counts.strictCoreReduction++;
   let A=[...V].filter(i=>i>1&&f.h[i]===1).length,B=V.size-2-A;
   ck(BigInt(K)<=BigInt(y+4+2*A)*pow(2,B),"two-type exposure cap");counts.coreBound++;
   let curr=new Set([0,1]),a=0,b=0;
   for(;;){let r=coreEval(f,curr,sg),G=r.H+curr.size+y-1;ck(BigInt(G)<=BigInt(y+4+2*a)*pow(2,b),"potential cap");if(K<=G)break;
     ck(r.R!==1n&&r.A.length>0,"protected exposure");let v=r.A.reduce((x,j)=>f.s2[j]+val(f.p[j]-BigInt(sg[j]),2)<f.s2[x]+val(f.p[x]-BigInt(sg[x]),2)?j:x),t=f.s2[v]+val(f.p[v]-BigInt(sg[v]),2);
     ck(t<=val(r.R-1n,2)&&t<K&&V.has(v),"forced signed child");curr.add(v);if(f.h[v]===1){a++;counts.unitHeightSteps++}else{b++;counts.highHeightSteps++}
   }checkParity(f,w0,K);counts.constructedMixedRoots++;
 }
 return {status:"PASS",counts,scope:"Exhaustive signed frontier configurations on completed small local source trees; genuine local 3-supplier trees without source claim; and synthetic high-precision mixed-height trees. Finite exact integer regressions only, no full H2 witness."};
}
console.log(JSON.stringify(independent(),null,2));
