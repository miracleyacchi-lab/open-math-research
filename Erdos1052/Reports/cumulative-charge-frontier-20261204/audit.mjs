function audit(){
  let state=105220261204n;
  function rand(n){state=(1664525n*state+1013904223n)%4294967296n;return Number(state%BigInt(n))}
  const pow=(b,k)=>BigInt(b)**BigInt(k), abs=x=>x<0n?-x:x, mod=(a,b)=>(a%b+b)%b;
  const counts={forests:0,weightedCuts:0,weightedCongruences:0,normChecks:0,signChecks:0,latticeChecks:0,conditionalBudgetChecks:0,firstCrossingChecks:0,dagChecks:0,chainBounds:0,actualLocalClosures:0,actualCuts:0,rankImplications:0,groupedImplications:0};
  function check(b,msg){if(!b)throw Error(msg)}
  function forest(parent,h,w){
    const N=parent.length, children=Array.from({length:N},()=>[]), roots=[], labels=Array(N),cum2=[],cum5=[];
    for(let i=0;i<N;i++){if(parent[i]<0)roots.push(i);else children[parent[i]].push(i);cum2[i]=h[i]+(parent[i]<0?0:cum2[parent[i]]);cum5[i]=w[i]+(parent[i]<0?0:cum5[parent[i]])}
    function mul(a){return a.reduce((x,y)=>x*y,1n)}
    for(let i=N-1;i>=0;i--) labels[i]=pow(2,h[i])*pow(5,w[i])*mul(children[i].map(j=>labels[j]))-1n;
    const P=mul(roots.map(i=>labels[i]));
    function ancestor(i,j){for(let t=parent[j];t>=0;t=parent[t])if(t===i)return true;return false}
    function cut(A,T,beta){
      let a=new Set(A);
      let hidden=Array.from({length:N},(_,i)=>A.some(j=>i===j||ancestor(j,i)));
      let HU=0,WU=0,HV=0,WV=0;
      for(let i=0;i<N;i++)if(hidden[i]){HU+=h[i];WU+=w[i]}else{HV+=h[i];WV+=w[i]}
      const z=[];
      for(let i=N-1;i>=0;i--)if(a.has(i))z[i]=-1n;else if(!hidden[i])z[i]=pow(2,h[i])*pow(5,w[i])*mul(children[i].map(j=>z[j]))-1n;
      const R=mul(roots.map(i=>z[i]));
      const M=pow(beta,T);
      check(mod(P-R,M)===0n,"weighted congruence");counts.weightedCongruences++;
      check(abs(R)<=pow(2,HV+A.length)*pow(5,WV),"norm");counts.normChecks++;
      check((R<0n)===(A.length%2===1),"sign");counts.signChecks++;
      if(beta===5&&T>0&&mod(2n*P-1n,M)===0n){
        check(abs(2n*R)>= (A.length%2?3n*M-1n:M+1n),"signed lattice");counts.latticeChecks++;
      }
      return {hidden,HU,WU,HV,WV,R}
    }
    function first(cum,T){return cum.map((x,i)=>x>=T&&(parent[i]<0||cum[parent[i]]<T)?i:-1).filter(i=>i>=0)}
    return {N,parent,h,w,labels,cum2,cum5,roots,P,ancestor,cut,first}
  }
  for(let iter=0;iter<700;iter++){
    const N=1+rand(15),p=[],h=[],w=[];
    for(let i=0;i<N;i++){p[i]=i===0||rand(4)===0?-1:rand(i);h[i]=1+rand(7);w[i]=rand(7);if(h[i]===1&&w[i]===0){h[i]=2}}
    const f=forest(p,h,w);counts.forests++;
    for(const [base,cum] of [[2,f.cum2],[5,f.cum5]]){
      for(let t=1;t<=Math.max(...cum);t++){
        const A=f.first(cum,t);const r=f.cut(A,t,base);
        check(r.hidden.every((x,i)=>x===(cum[i]>=t)),"first crossing");counts.firstCrossingChecks++;counts.weightedCuts++;
      }
      for(let k=0;k<4;k++){
        const A=[];for(let i=0;i<N;i++)if(rand(3)===0&&!A.some(j=>f.ancestor(j,i)))A.push(i);
        if(A.length){const t=Math.min(...A.map(i=>cum[i]));f.cut(A,t,base);counts.weightedCuts++}
      }
    }
    // Weighted incomparability DAG. Test exact count and chain-deletion upper bounds.
    const inds=Array.from({length:N},(_,i)=>i).filter(i=>w[i]>0).sort((i,j)=>f.cum5[i]-f.cum5[j]||i-j);
    const k=inds.length;let paths=[],total=0n;
    for(let i=0;i<k;i++){paths[i]=1n;for(let j=0;j<i;j++)if(!f.ancestor(inds[j],inds[i]))paths[i]+=paths[j];total+=paths[i]}
    let brute=0n;
    for(let mask=1;mask<2**k;mask++){let prev=-1,ok=true;for(let i=0;i<k;i++)if(mask&(1<<i)){if(prev>=0&&f.ancestor(inds[prev],inds[i])){ok=false;break}prev=i}if(ok)brute++}
    check(brute===total,"DAG path count");counts.dagChecks++;
    // A maximum chain in the positive-charge subforest.
    let chain=[];for(let i=0;i<N;i++){let c=[];for(let j=i;j>=0;j=p[j])if(w[j]>0)c.push(j);if(c.length>chain.length)chain=c}
    const m=chain.length,r=k-m;
    function choose(n,j){if(j<0||j>n)return 0n;let a=1n;for(let i=1;i<=j;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
    let bound=-1n;for(let j=0;j<=r;j++){let z=0n;for(let l=0;l<=Math.min(m,j+1);l++)z+=choose(m,l);bound+=choose(r,j)*z}
    check(total<=bound,"chain binomial bound");counts.chainBounds++;
    if(r===0)check(total===BigInt(m),"one-chain count");
    if(r===1)check(total<=BigInt(2*m+1+Math.floor(m*m/4)),"one off-chain");
  }
  // Exact integer lattice and saturation implications, no approximations.
  for(let T=1;T<=20;T++){
    const M=pow(5,T);
    for(let k=-39;k<=41;k+=1)if((k%4+4)%4===1){
      const R=(1n+BigInt(k)*M)/2n;
      const lower=R<0n?3n*M-1n:M+1n;
      check(abs(2n*R)>=lower,"lattice lower");counts.latticeChecks++;
      for(let d=0;d<=5;d++)for(let WU=0;WU<=12;WU++)for(let e=1;e<=25;e++){
        if(abs(2n*R)*pow(2,d)*pow(5,WU)<2n*pow(5,e)){
          check(T+WU<=e,"integer budget");
          if(T+WU===e){check(R>0n&&d===0&&2n*R===M+1n,"saturation");}
          counts.conditionalBudgetChecks++;
        }
      }
    }
  }
  // Actual local five-source closures: small e only, not claimed H2.
  function factor(n){const a=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){while(n%p===0n){a.push(p);n/=p}}if(n>1n)a.push(n);return a}
  for(let e=1;e<=10;e++){
    const p=[],h=[],w=[],pr=[],seen=new Set();let ok=true;
    function add(q,par){if(q===2n||q===5n||seen.has(q.toString())){ok=false;return}
      const i=p.length;seen.add(q.toString());p.push(par);pr.push(q);let hh=0,ww=0,n=q+1n;while(n%2n===0n){hh++;n/=2n}while(n%5n===0n){ww++;n/=5n}h.push(hh);w.push(ww);for(const c of factor(n))add(c,i)
    }
    const Q=(pow(5,e)+1n)/2n;for(const q of factor(Q))add(q,-1);
    if(!ok)continue;
    const H=h.reduce((a,b)=>a+b,0),W=w.reduce((a,b)=>a+b,0),X=e-W;
    if(X<1||pow(2,H)>=pow(5,X))continue;
    const f=forest(p,h,w);check(f.P===Q&&pr.every((q,i)=>q===f.labels[i]),"actual closure");
    counts.actualLocalClosures++;
    for(let T=1;T<=e;T++){
      const A=f.first(f.cum5,T);if(A.length===0)continue;
      const q=f.cut(A,T,5);check(T+q.WU<=e,"actual cumulative");
      if(A.length%2||q.HU>A.length)check(T+q.WU<e,"strict actual cumulative");
      if(T+q.WU===e)check(A.length%2===0&&A.every(i=>w[i]>0&&w[i]%2===0)&&new Set(A.map(i=>w[i])).size===A.length,"saturation leaves");
      counts.actualCuts++;
    }
    const desc=w.filter(x=>x>0).sort((a,b)=>b-a);let sum=0;
    for(let i=0;i<desc.length;i++){sum+=desc[i];const k=i+1;check(sum+desc[i]<=e&&(k+1)*desc[i]<=e-1,"rank");if(e%2||k%2)check(sum+desc[i]<e,"strict rank");counts.rankImplications++}
    if(e%2){let z=X-1;for(const u of new Set(desc))z*=1+desc.filter(x=>x===u).length;check(e<=1+z,"odd grouped");counts.groupedImplications++}
  }
  return {status:"PASS",counts,notes:"Synthetic forests may have composite or repeated labels. Local closures are not full H2 solutions. Finite regressions do not establish universal proof."};
}
console.log(JSON.stringify(audit(),null,2));
