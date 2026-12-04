function audit(){
  let seed=105220261204n;
  const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  const pow=(b,n)=>BigInt(b)**BigInt(n),prod=a=>a.reduce((s,x)=>s*x,1n),sum=a=>a.reduce((s,x)=>s+x,0n),abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,ck=(ok,m)=>{if(!ok)throw Error(m)};
  const val2=x=>{x=abs(x);if(!x)return Infinity;let t=0;while(x%2n===0n){x/=2n;t++}return t};
  const bit=x=>x.toString(2).length;
  const counts={syntheticForests:0,cuts:0,refinedNorms:0,protectedThreeCuts:0,strictImprovements:0,negativePathChecks:0,expandedPolynomials:0,coefficientValuations:0,evaluationIdentities:0,minimumParityChecks:0,evenMinima:0,pairPrecisionChecks:0,localSources:0,rejectedSources:0,localSourceCuts:0,integerBudgets:0,strictBudgets:0,rankChecks:0,highPrecisionThreeControls:0,localLatticeChecks:0,fivePacketControls:0,fiveBudgetChecks:0,constantComparisons:0};
  function make(pa,h,w){
    const N=pa.length,ch=Array.from({length:N},()=>[]),roots=[],p=[],t=[];
    for(let i=0;i<N;i++){if(pa[i]<0)roots.push(i);else ch[pa[i]].push(i);t[i]=h[i]+(pa[i]<0?0:t[pa[i]])}
    for(let i=N-1;i>=0;i--){p[i]=pow(2,h[i])*pow(5,w[i])*prod(ch[i].map(j=>p[j]))-1n;ck(p[i]>1n&&p[i]%2n===1n,"positive odd label")}
    return {N,pa,h,w,ch,roots,p,t};
  }
  function randCut(f,protect){
    let A=[];const visit=i=>{if(!protect.has(i)&&rnd(3)===0){A.push(i);return}for(let v of f.ch[i])visit(v)};
    for(let r of f.roots)visit(r);return A;
  }
  function evalCut(f,A,expand=true){
    const cut=new Set(A),U=new Set();
    function hide(v){U.add(v);for(let x of f.ch[v])hide(x)}
    for(let a of A)hide(a);
    let V=Array.from({length:f.N},(_,i)=>i).filter(i=>!U.has(i)),z=[];
    for(let i=f.N-1;i>=0;i--){if(cut.has(i))z[i]=-1n;else if(!U.has(i))z[i]=pow(2,f.h[i])*pow(5,f.w[i])*prod(f.ch[i].map(v=>z[v]))-1n}
    let R=prod(f.roots.map(i=>z[i])),H=V.reduce((s,i)=>s+f.h[i],0),W=V.reduce((s,i)=>s+f.w[i],0),HU=[...U].reduce((s,i)=>s+f.h[i],0),WU=[...U].reduce((s,i)=>s+f.w[i],0);
    const neg=V.filter(i=>z[i]<0n),nu=neg.filter(i=>!f.ch[i].some(v=>!U.has(v)&&z[v]<0n)).length;
    const protect3=V.some(i=>f.p[i]===3n&&f.ch[i].length===0);
    ck(nu<=A.length&&nu<=neg.length,"negative terminal count");counts.negativePathChecks++;
    ck(R!==0n&&(R<0n)===(A.length%2===1),"sign");
    ck(abs(R)<=pow(2,H+nu)*pow(5,W),"refined norm");counts.refinedNorms++;
    if(protect3){ck(4n*abs(R)<=3n*pow(2,H+nu)*pow(5,W)&&abs(R)>1n,"protected three");counts.protectedThreeCuts++}
    if(nu<A.length)counts.strictImprovements++;
    counts.cuts++;
    if(expand&&A.length<=9){
      const poly=[],cutIndex=new Map(A.map((v,i)=>[v,i]));
      function mult(a,b){let c=new Map();for(let [i,x] of a)for(let [j,y] of b){ck((i&j)===0,"disjoint supports");c.set(i|j,(c.get(i|j)||0n)+x*y)}return c}
      for(let i=f.N-1;i>=0;i--){
        if(cut.has(i)){poly[i]=new Map([[0,-1n],[1<<cutIndex.get(i),1n]])}
        else if(!U.has(i)){
          let p=new Map([[0,pow(2,f.h[i])*pow(5,f.w[i])]]);
          for(let v of f.ch[i])p=mult(p,poly[v]);
          p.set(0,p.get(0)-1n);poly[i]=p;
        }
      }
      let p=new Map([[0,1n]]);for(let i of f.roots)p=mult(p,poly[i]);
      ck(p.size===1<<A.length&&p.get(0)===R,"full multiaffine support");
      let value=0n,linear=0n,leastPair=Infinity;
      for(let [mask,a] of p){
        let anc=new Set(),paths=new Set(),term=a,size=0;
        for(let i=0;i<A.length;i++)if(mask&(1<<i)){
          let v=A[i];term*=f.p[v]+1n;size++;paths.add(v);
          for(let u=f.pa[v];u>=0;u=f.pa[u]){anc.add(u);paths.add(u)}
        }
        ck(a!==0n&&val2(a)===[...anc].reduce((s,v)=>s+f.h[v],0),"coefficient valuation");
        ck(val2(term)===[...paths].reduce((s,v)=>s+f.h[v],0),"term valuation");
        if(size===1)linear+=term;
        if(size===2)leastPair=Math.min(leastPair,val2(term));
        value+=term;counts.coefficientValuations++;
      }
      const Q=prod(f.roots.map(i=>f.p[i]));
      ck(value===Q,"evaluation");counts.evaluationIdentities++;
      if(A.length){
        let tmin=Math.min(...A.map(i=>f.t[i])),m=A.filter(i=>f.t[i]===tmin).length,V2=val2(Q-R);
        ck(V2>=tmin&&((m%2===1)?V2===tmin:V2>=tmin+1),"minimum parity");counts.minimumParityChecks++;if(m%2===0)counts.evenMinima++;
        if(Number.isFinite(leastPair)){ck(mod(Q-R-linear,pow(2,leastPair))===0n,"pair precision");counts.pairPrecisionChecks++}
      }
      counts.expandedPolynomials++;
    }
    return {R,H,W,HU,WU,nu,protect3};
  }
  for(let k=0;k<700;k++){
    const N=2+rnd(9),pa=[-1],h=[1+rnd(4)],w=[rnd(3)],protectedSet=new Set();
    if(k%3===0){h[0]=1;pa.push(0);h.push(2);w.push(0);protectedSet.add(0);protectedSet.add(1)}
    for(let i=pa.length;i<N;i++){let v=(k%3===0)?(i===2?0:(rnd(i-1)===0?0:1+rnd(i-1))):rnd(i+2)-2;if(v===1&&k%3===0)v=0;pa.push(v<0?-1:v);h.push(1+rnd(6));w.push(rnd(3))}
    let parents=new Set(pa.filter(x=>x>=0));
    for(let i=0;i<N;i++)if(!parents.has(i)&&h[i]===1&&w[i]===0)h[i]=2;
    // The synthetic protected child remains a genuine leaf 3.
    if(k%3===0)ck(!parents.has(1),"protected leaf");
    const f=make(pa,h,w);counts.syntheticForests++;
    for(let j=0;j<4;j++)evalCut(f,randCut(f,protectedSet));
  }
  function fac(n){const a=[];for(let p=2n;p*p<=n;p+=p===2n?1n:2n)while(n%p===0n){a.push(p);n/=p}if(n>1n)a.push(n);return a}
  function closure(beta,n){
    let Q=pow(beta,n)+1n,odd=Q,other=7-beta,c0=0;
    while(odd%BigInt(other)===0n){odd/=BigInt(other);c0++}
    let seen=new Set(),pa=[],h=[],w=[],ok=true;
    function add(p,par){
      if(p===2n||p===5n||seen.has(String(p))){ok=false;return}
      seen.add(String(p));let x=p+1n,H=0,W=0;
      while(x%2n===0n){x/=2n;H++}while(x%5n===0n){x/=5n;W++}
      let i=pa.length;pa.push(par);h.push(H);w.push(W);
      for(let v of fac(x))add(v,i);
    }
    for(let p of fac(odd))add(p,-1);
    if(!ok||!pa.length)return null;
    const f=make(pa,h,w);ck(prod(f.roots.map(i=>f.p[i]))===odd,"source product");
    return {f,Q,c0,Fnum:prod(f.p.map(x=>x+1n)),Fden:prod(f.p)};
  }
  function firstCut(f,T,base){
    let A=[];const visit=(i,t)=>{let b=t+(base===2?f.h[i]:f.w[i]);if(b>=T){A.push(i);return}for(let v of f.ch[i])visit(v,b)};
    for(let i of f.roots)visit(i,0);return A;
  }
  function mu(T,c0,eps){
    if(!c0)return 1n;
    const D=pow(5,c0);
    for(let j=1n;j<=D;j++)if(mod(1n+eps*j*pow(2,T),D)===0n)return j;
    throw Error("no signed class")
  }
  for(let n=1;n<=26;n++){
    const obj=closure(2,n);if(!obj||160n*obj.Fnum>=313n*obj.Fden){counts.rejectedSources++;continue}
    const {f,Q,c0,Fnum,Fden}=obj;
    counts.localSources++;
    for(let T=c0?7:4;T<=n;T++){
      const A=firstCut(f,T,2),r=evalCut(f,A);
      const R=pow(5,c0)*r.R,eps=R>0n?1n:-1n,j=mu(T,c0,eps),M=pow(2,T);
      ck(mod(R-1n,M)===0n&&R!==1n&&abs(R)>=j*M+eps,"source signed lattice");
      if(!c0)ck(r.protect3,"three retained");
      ck(T+r.HU-r.nu+bit(pow(5,r.WU))-1<=n,"binary budget");counts.integerBudgets++;
      if(j>=2n&&T>=7){ck(T+r.HU-r.nu+bit(pow(5,r.WU))-1<=n-1,"strict budget");counts.strictBudgets++}
      counts.localSourceCuts++;
    }
    if(n>=7){
      let hs=f.h.slice().sort((a,b)=>b-a);
      for(let i=0;i<hs.length;i++){let r=i+1,T=hs[i],m=c0?7:4;if(T>=m){ck((r+1)*T<=n+r,"rank");counts.rankChecks++}}
    }
  }
  // Synthetic high-precision 3-root controls, local row identities only.
  for(let K=4;K<=13;K++)for(let it=0;it<10;it++){
    let m=1+2*rnd(3),pa=[-1,0],h=[1,2],w=[0,0];
    for(let i=0;i<m;i++){pa.push(0);h.push(K-1+rnd(6));w.push(rnd(2))}
    let f=make(pa,h,w),J=prod(f.ch[0].map(i=>f.p[i])),D=pow(2,K-1),z=J%D,W=0;
    while(z!==1n&&W<=Number(D)){z=z*5n%D;W++}
    ck(W<=Number(D),"5 group");w[0]=W;f=make(pa,h,w);
    const A=f.ch[0].filter(i=>i!==1),r=evalCut(f,A);
    ck(mod(f.p[0]-1n,pow(2,K))===0n&&mod(r.R-1n,pow(2,K))===0n,"root congruence");
    const eps=r.R>0n?1n:-1n,L=3n*pow(5,W),j=abs(r.R-1n)/pow(2,K);
    ck(mod(1n+eps*j*pow(2,K-1),L)===0n,"local signed congruence");
    // In this particular complete cut the exact value is known; minimal residue calculated via inverse, no loop up to 5^W.
    let a=pow(2,K-1),b=L,x=1n,y=0n;
    while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}
    ck(a===1n,"inverse");
    let m0=mod(-eps*x,L);if(m0===0n)m0=L;
    ck(j>=m0&&4n*(m0*pow(2,K)+eps)<=3n*pow(2,r.H+r.nu)*pow(5,r.W),"local core bound");
    ck(r.H+r.nu+bit(pow(5,r.W))-1>=K,"local charge floor");
    counts.highPrecisionThreeControls++;counts.localLatticeChecks++;
  }
  for(let e=1;e<=12;e++){
    let o=closure(5,e);if(!o)continue;
    const {f,Fnum,Fden}=o,H=sum(f.h.map(BigInt)),W=sum(f.w.map(BigInt)),X=BigInt(e)-W;
    if(X<=0n||pow(2,H)>=pow(5,X))continue;
    counts.fivePacketControls++;
    for(let T=1;T<=e;T++){
      const A=firstCut(f,T,5),r=evalCut(f,A);
      ck(mod(2n*r.R-1n,pow(5,T))===0n,"five source congruence");
      ck(T+r.WU<=e,"five budget");
      if(r.HU>r.nu||A.length%2===1)ck(T+r.WU<=e-1,"five strict");
      if(A.length&&T+r.WU===e)ck(r.HU===r.nu&&r.nu===A.length,"five saturation");
      counts.fiveBudgetChecks++;
    }
  }
  ck(313n*129n<320n*127n&&313n*129n<160n*255n,"global constants");counts.constantComparisons+=2;
  ck(3n*17n<4n*15n,"protected constant");counts.constantComparisons++;
  return {status:"PASS",counts,scope:"Exact BigInt controls of signed cut norms, protected three, multiaffine valuations, and actual small local source closures. Synthetic labels may be composite/repeated; no full H2 solution or proof by testing. Local source cases need not extend to full E."};
}
console.log(JSON.stringify(audit(),null,2));
