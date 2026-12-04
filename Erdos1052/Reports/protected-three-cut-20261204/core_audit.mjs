function auditCore(){
  let seed=32105220261204n;
  const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  const pow=(b,n)=>BigInt(b)**BigInt(n),prod=a=>a.reduce((s,x)=>s*x,1n),sum=a=>a.reduce((s,x)=>s+x,0n),abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,ck=(ok,m)=>{if(!ok)throw Error(m)};
  const ell=x=>x.toString(2).length-1;
  const v2=x=>{x=abs(x);if(x===0n)throw Error("zero valuation");let k=0;while(x%2n===0n){x/=2n;k++}return k};
  const counts={constructedHighPrecision:0,randomThreeTrees:0,highPrecisionRandom:0,lowCoreCardinalities:0,coreExtensionSteps:0,frontierCongruences:0,visibleHeightBounds:0,arbitraryCoreChecks:0,oneRowCases:0,abstractRankControls:0,exactLocalCuts:0,strictMuComparisons:0};
  function make(pa,h,w){
    const N=pa.length,ch=Array.from({length:N},()=>[]),p=[],t=[];
    for(let i=0;i<N;i++){if(pa[i]>=0)ch[pa[i]].push(i);t[i]=h[i]+(pa[i]<0?0:t[pa[i]])}
    for(let i=N-1;i>=0;i--){p[i]=pow(2,h[i])*pow(5,w[i])*prod(ch[i].map(x=>p[x]))-1n;ck(p[i]>1n&&p[i]%2n===1n,"label")}
    ck(pa[1]===0&&p[1]===3n&&ch[1].length===0&&h[0]===1,"protected root");
    return {N,pa,h,w,p,t,ch};
  }
  function cut(f,V){
    const A=[];
    for(let i of V)for(let v of f.ch[i])if(!V.has(v))A.push(v);
    const F=new Set(A),z=[];
    for(let i=f.N-1;i>=0;i--){if(F.has(i))z[i]=-1n;else if(V.has(i))z[i]=pow(2,f.h[i])*pow(5,f.w[i])*prod(f.ch[i].map(x=>z[x]))-1n}
    const H=[...V].reduce((s,i)=>s+f.h[i],0),W=[...V].reduce((s,i)=>s+f.w[i],0),
      nu=[...V].filter(i=>z[i]<0n&&!f.ch[i].some(c=>V.has(c)&&z[c]<0n)).length;
    ck(V.has(0)&&V.has(1)&&z[0]!==1n&&z[0]%2n!==0n,"nondegenerate");
    ck(4n*abs(z[0])<=3n*pow(2,H+nu)*pow(5,W),"refined norm");
    const k0=v2(z[0]-1n),L=H+nu+ell(pow(5,W));
    ck(k0<=L&&nu<=V.size-1,"valuation cost");
    if(A.length){const t=Math.min(...A.map(v=>f.t[v]));ck(mod(f.p[0]-z[0],pow(2,t))===0n,"frontier congruence");counts.frontierCongruences++}
    counts.arbitraryCoreChecks++;
    return {A,R:z[0],H,W,nu,k0,L};
  }
  function check(f,K){
    ck(v2(f.p[0]-1n)>=K&&K>=4,"actual precision");
    const Y=ell(pow(5,f.w.reduce((x,y)=>x+y,0))),N=f.t.filter(t=>t<K).length;
    ck(N>=2&&BigInt(K)<=BigInt(Y+4)*pow(2,N-2),"low-core cardinality bound");counts.lowCoreCardinalities++;
    let V=new Set([0,1]),m=2;
    for(;;){
      const r=cut(f,V),G=r.H+m+Y-1;
      ck(BigInt(G)<=BigInt(Y+4)*pow(2,m-2),"exposure growth");
      counts.visibleHeightBounds++;
      if(K<=G)break;
      ck(r.A.length>0&&K>r.k0,"nonterminal frontier");
      const next=r.A.reduce((i,j)=>f.t[i]<=f.t[j]?i:j);
      ck(f.t[next]<=r.k0&&f.t[next]<K,"bounded next cumulative height");
      V.add(next);m++;counts.coreExtensionSteps++;
      ck(m<=N,"exposure in low core");
    }
    // Any cut with all boundary cumulative heights >=K gives a bound on K.
    const allLow=new Set(Array.from({length:f.N},(_,i)=>i).filter(i=>f.t[i]<K));
    const r=cut(f,allLow);
    ck(K<=r.k0&&K<=r.L,"local bound");
    if(allLow.size===2)counts.oneRowCases++;
  }
  // High precision from a relaxed dyadic padding construction, with zero five charge.
  // These are deliberately integer labels, not prime-source examples.
  for(let K=5;K<=60;K++){
    let pa=[-1,0,0],h=[1,2,K+3],w=[0,0,0],J=3n*(pow(2,K+3)-1n),D=pow(2,K-1);
    for(let t=2;t<=K-2;t++){
      if(mod(J-1n,pow(2,t+1))!==0n){
        let p=0,j=t-1;
        for(let i=0;i<j;i++){pa.push(p);h.push(1);w.push(0);p=pa.length-1}
        let E=K+4+t;pa.push(p);h.push(E);w.push(0);
        let label=1n+pow(2,j)*(pow(2,E)-2n);
        J=mod(J*label,D);
      }
    }
    ck(mod(J-1n,D)===0n,"padding residue");
    const f=make(pa,h,w);
    check(f,K);counts.constructedHighPrecision++;
  }
  for(let it=0;it<700;it++){
    const N=3+rnd(14),pa=[-1,0],h=[1,2],w=[rnd(3),0];
    for(let i=2;i<N;i++){let p=rnd(i-1);if(p>=1)p++;pa.push(p);h.push(1+rnd(12));w.push(rnd(3))}
    let used=new Set(pa.filter(x=>x>=0));for(let i=2;i<N;i++)if(!used.has(i)&&h[i]===1&&w[i]===0)h[i]=2;
    const f=make(pa,h,w),K=v2(f.p[0]-1n);counts.randomThreeTrees++;
    if(K>=4){check(f,K);counts.highPrecisionRandom++}
    // Also check arbitrary ancestor-closed cores; no modulus is assumed here.
    let V=new Set([0,1]);for(let i=2;i<N;i++)if(V.has(pa[i])&&rnd(2)===0)V.add(i);
    cut(f,V);
  }
  // Abstract integer rank consequence from an already established cut budget.
  // Local rank hypotheses of the full source are not inferred from these profiles.
  for(let it=0;it<20000;it++){
    let n=7+rnd(5000),r=1+rnd(40),T=4+rnd(200);
    let S=r*T+rnd(100),extra=rnd(100),nu=rnd(r+extra+1);
    // Hidden extra vertices each contribute >=1 to H.
    let H=S+extra,weight=rnd(100);
    if(T+H-nu+weight<=n){
      ck(H-nu>=r*T-r&&T<=1+Math.floor((n-1)/(r+1)),"rank consequence");counts.abstractRankControls++;
    }
  }
  // Exact local least coefficient calculation and its strict improvement.
  for(let T=7;T<=50;T++)for(let c=1;c<=2;c++)for(let eps of [-1n,1n]){
    let D=pow(5,c),M=pow(2,T),j=1n;
    while(mod(1n+eps*j*M,D)!==0n)j++;
    ck(j<=D&&((T%2===1)?j>=2n:true),"mu lattice");
    if(j>=2n){ck(313n*(M+1n)<160n*(2n*M-1n),"strict comparison");counts.strictMuComparisons++}
  }
  return {status:"PASS",counts,scope:"Independent exact arithmetic tests of the protected-root exposure bound and rank consequences. High-precision constructed and random integer trees are not asserted prime or actual source factors. No full H2 solution; no finite verification replaces the symbolic theorem."}
}
console.log(JSON.stringify(auditCore(),null,2));
