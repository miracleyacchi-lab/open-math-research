// Deterministic exact BigInt arithmetic regression, not a proof of H2.
function audit(){
 const abs=n=>n<0n?-n:n,prod=a=>a.reduce((s,v)=>s*v,1n),norm=a=>a.reduce((s,v)=>s+abs(v),0n);
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return abs(a)};
 const ceilLog=(n,b)=>{let j=0,z=1n;while(z<n){z*=b;j++;}return j};
 const val=(a,x)=>a.reduceRight((z,c)=>z*x+c,0n);
 const mul=(a,b)=>{const z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return z};
 const polyProd=a=>a.reduce(mul,[1n]);
 const assert=(a,m)=>{if(!a)throw Error(m)};
 let state=10520812;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 const counts={artificialPaths:0,artificialForests:0,genuineCuts:0,monicNonconstantAllocations:0,zeroClusters:0,terms:0,cycleWitnesses:0,antichains:0,subtreeWeightIdentities:0,rootSumChecks:0,residualFactorAllocations:0,abstractWeightSteps:0};
 function cluster(terms,J,beta){
  terms=terms.filter(t=>t.c!==0n).sort((a,b)=>a.e-b.e);counts.terms+=terms.length;
  let groups=[],cur=[];
  for(const t of terms){if(cur.length&&t.e-cur.at(-1).e>=J){groups.push(cur);cur=[];}cur.push(t);}
  if(cur.length)groups.push(cur);
  for(const G of groups){const lo=G[0].e;assert(G.reduce((s,t)=>s+t.c*beta**BigInt(t.e-lo),0n)===0n,"zero cluster");counts.zeroClusters++;}
  return groups;
 }
 function control(beta,g,par,h,u,v,G,C,kind){
  const r=par.length,x=beta**BigInt(g),roots=par.map((p,i)=>p<0?i:-1).filter(i=>i>=0);
  const kids=par.map((_,i)=>par.map((p,j)=>p===i?j:-1).filter(j=>j>=0));
  let m=[],f=Array(r),sub=Array(r),H=Array(r),deg=Array(r),W=Array(r),Msub=Array(r);
  for(let i=0;i<r;i++){
   const a=u[i]*val(G[i],x)*beta**BigInt(h[i]);assert(a%v[i]===0n&&a/v[i]>=2n,"integer multiplier");m.push(a/v[i]);
   assert(gcd(u[i],v[i])===1n&&G[i].at(-1)===1n,"monic/reduced");
  }
  for(let i=r-1;i>=0;i--){
   f[i]=m[i]*prod(kids[i].map(j=>f[j]))-1n;if(f[i]<=0n)return false;
   sub[i]=(1<<i)|kids[i].reduce((a,j)=>a|sub[j],0);
   H[i]=h[i]+kids[i].reduce((a,j)=>a+H[j],0);
   deg[i]=G[i].length-1+kids[i].reduce((a,j)=>a+deg[j],0);
   W[i]=H[i]+deg[i]*g;
   Msub[i]=m[i]*prod(kids[i].map(j=>Msub[j]));
   assert(Msub[i]>=f[i]+1n,"subtree product");
   counts.subtreeWeightIdentities++;
  }
  const pv=C*prod(m),qv=C*prod(roots.map(i=>f[i])),dg=G.reduce((a,p)=>a+p.length-1,0);
  let d=Math.max(2,dg);
  if(pv%x!==0n||qv<=x**BigInt(d))return false;
  const P=Array(d+1).fill(0n),Q=Array(d+1).fill(0n);
  P[d]=1n;P[1]=(pv-x**BigInt(d))/x;Q[d]=1n;Q[0]=qv-x**BigInt(d);
  assert(P[0]===0n&&Q[0]>0n&&val(P,x)===pv&&val(Q,x)===qv,"artificial polys");
  const D=prod(v),M=prod(v.map((z,i)=>z>u[i]*norm(G[i])?z:u[i]*norm(G[i])));
  const pref=(I)=>{let a=polyProd(I.map(i=>G[i])),b=D/prod(I.map(i=>v[i]))*prod(I.map(i=>u[i]));return a.map(c=>b*c)};
  const Iall=Array.from({length:r},(_,i)=>i),Htot=h.reduce((a,b)=>a+b,0),Wtot=Htot+dg*g;
  assert(roots.reduce((a,i)=>a+W[i],0)===Wtot,"root weights");counts.rootSumChecks++;
  const aterms=[],bterms=[],pterms=(target,p,c)=>p.forEach((v,k)=>{if(v)target.push({c:c*v,e:k*g,k,I:[],src:true})});
  pterms(aterms,P,D);pterms(aterms,Q,-D);pterms(bterms,P,D);
  pref(Iall).forEach((c,k)=>{if(c)bterms.push({c:-C*c,e:Htot+k*g,k,I:[],src:false})});
  let A=0;
  for(let mask=1;mask<(1<<r);mask++){
   const I=Iall.filter(i=>mask>>i&1);
   if(I.some(i=>(sub[i]&mask)!==(1<<i)))continue;
   A++;let union=I.reduce((a,i)=>a|sub[i],0),R=Iall.filter(i=>!(union>>i&1)),pol=pref(R);
   const ww=I.reduce((a,i)=>a+W[i],0);
   const e0=Htot-I.reduce((a,i)=>a+H[i],0);
   pol.forEach((c,k)=>{if(c){let j=pol.length-1-k;assert(e0+k*g===Wtot-ww-j*g,"antichain exponent");aterms.push({c:C*(I.length%2?-1n:1n)*c,e:e0+k*g,I,j,src:false})}});
  }
  counts.antichains+=A;
  const N=M*(2n*norm(P)+norm(Q)+C*BigInt(A+1)),J=1+ceilLog(N,beta);
  assert([...aterms,...bterms].reduce((a,t)=>a+abs(t.c),0n)<=N,"forest norm");
  const ac=cluster(aterms,J,beta),bc=cluster(bterms,J,beta);
  for(const cg of ac){
   const pos=cg.find(t=>t.c>0n);assert(pos,"positive");
   for(const t of cg.filter(t=>!t.src&&t.I.length===1&&t.j===0)){
    assert(t.c<0n,"negative singleton");
    if(!pos.src)assert(pos.I.length>=2||pos.j>=1,"positive partner not leading singleton");
   }
  }
  if(g>J)assert(Math.abs(Wtot-d*g)<J,"leading degree gap");
  counts.monicNonconstantAllocations+=G.filter(f=>f.length>1).length;
  if(par.every((p,i)=>p===i-1)){
   const U=[],V=[];
   const push=(ts,c,k,j,Hj)=>{if(c)ts.push({c,k,j,e:k*g+Hj})};
   P.forEach((c,k)=>push(U,D*c,k,0,0));Q.forEach((c,k)=>push(U,-D*c,k,0,0));
   let Hj=0;
   for(let j=0;j<r;j++){pref(Iall.slice(0,j)).forEach((c,k)=>push(U,-C*c,k,j,Hj));Hj+=h[j];}
   P.forEach((c,k)=>push(V,D*c,k,0,0));
   pref(Iall).forEach((c,k)=>push(V,-C*c,k,r,Hj));
   const Np=M*(2n*norm(P)+norm(Q)+C*BigInt(r+1)),Jp=1+ceilLog(Np,beta);
   assert([...U,...V].reduce((a,t)=>a+abs(t.c),0n)<=Np,"path norm");
   let edges=[];
   for(const cg of [...cluster(U,Jp,beta),...cluster(V,Jp,beta)])
    for(let i=1;i<cg.length;i++){const a=cg[i-1],b=cg[i];edges.push([a.j,b.j,b.k-a.k,b.e-a.e]);}
   let adj=Array.from({length:r+1},()=>[]);
   for(const [i,j,k,delta] of edges){adj[i].push([j,k,delta]);adj[j].push([i,-k,-delta]);}
   let s=Array(r+1).fill(null),z=Array(r+1).fill(0),pa=Array(r+1).fill(-1),dp=Array(r+1).fill(0),witness=false;
   for(let i=0;i<=r;i++)if(s[i]===null){s[i]=0;let queue=[i];
    for(let k=0;k<queue.length;k++){let p=queue[k];for(const [q,l,del] of adj[p]){
     if(s[q]===null){s[q]=s[p]-l;z[q]=z[p]+del;pa[q]=p;dp[q]=dp[p]+1;queue.push(q);}
     else if(l+s[q]-s[p]!==0){
      let a=p,b=q,len=1;while(dp[a]>dp[b]){a=pa[a];len++;}while(dp[b]>dp[a]){b=pa[b];len++;}while(a!==b){a=pa[a];b=pa[b];len+=2;}
      const rhs=del-z[q]+z[p];
      assert((l+s[q]-s[p])*g===rhs&&Math.abs(rhs)<=len*(Jp-1)&&len<=r+1,"fundamental cycle");
      witness=true;
     }
    }}
   }
   assert(witness&&g<=(r+1)*(Jp-1),"path cycle");counts.cycleWitnesses++;
  }
  counts[kind]++;return true;
 }
 for(let z=0;z<240;z++){
  const r=1+rnd(9),beta=z%2?5n:2n,g=1+rnd(8),x=beta**BigInt(g);
  const par=Array.from({length:r},(_,i)=>z%3===0?i-1:i===0||rnd(5)===0?-1:rnd(i));
  const G=par.map((_,i)=>rnd(3)?[1n]:[BigInt(rnd(9))-3n,1n]);
  for(let i=0;i<r;i++)if(val(G[i],x)<=0n)G[i]=[1n];
  const h=par.map(()=>g+1+rnd(4)),u=[],v=[];
  for(let i=0;i<r;i++){let a=BigInt(1+rnd(13)),b=1n;const n=val(G[i],x);if(n%2n===0n&&a%2n!==0n)b=2n;let c=gcd(a,b);u.push(a/c);v.push(b/c);}
  control(beta,g,par,h,u,v,G,BigInt(1+rnd(5)),z%3===0?"artificialPaths":"artificialForests");
 }
 // Actual E examples, with artificial fixed-polynomial encodings at x=beta.
 for(const [a,e,l] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
  const P=l.map(BigInt),S2=2n**BigInt(a)+1n,S5=5n**BigInt(e)+1n;
  assert(S2*S5*prod(P.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(P),"E");
  for(const [beta,S] of [[2n,S2],[5n,S5]]){
   let ps=[],pa=[];
   function walk(p,j){let i=ps.length;ps.push(p);pa.push(j);for(const q of P)if((p+1n)%q===0n)walk(q,i);}
   for(const p of P)if(S%p===0n)walk(p,-1);
   for(let mask=1;mask<(1<<ps.length);mask++){
    const I=ps.map((_,i)=>i).filter(i=>mask>>i&1);
    if(I.some(i=>pa[i]>=0&&!(mask>>pa[i]&1)))continue;
    const par=I.map(i=>I.indexOf(pa[i])),h=[],u=[],v=[],G=[];
    for(let j=0;j<I.length;j++){
     let m=(ps[I[j]]+1n)/prod(I.filter(i=>pa[i]===I[j]).map(i=>ps[i])),k=0;while(m%beta===0n){m/=beta;k++}
     h.push(k);u.push(m);v.push(1n);G.push([1n]);
    }
    const C=S/prod(I.filter((_,j)=>par[j]<0).map(i=>ps[i]));
    control(beta,1,par,h,u,v,G,C,"genuineCuts");
   }
  }
 }
 // Exact rational height estimates for arbitrary factor allocation matrices (not actual E).
 for(let z=0;z<300;z++){
  const r=2+rnd(9),s=1+rnd(7),beta=5n,gamma=2n;
  let F=[],A=Array.from({length:r},()=>Array(s).fill(1n)),O=[],w=Array.from({length:r},()=>rnd(6));
  const primes=[3n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n,101n,103n,107n,109n,113n,127n,131n,137n];
  let C=1n;
  for(let j=0;j<s;j++){
   let q=1n;for(let k=j;k<primes.length;k+=s){const p=primes[k];q*=p;let a=rnd(r+1);if(a===r)C*=p;else A[a][j]*=p;}
   O.push(q);F.push(q*beta**BigInt(rnd(3))*gamma**BigInt(rnd(7)));
  }
  let assigned=F.map((_,j)=>A.reduce((k,a,i)=>a[j]>A[k][j]?i:k,0));
  const E=prod(O.map((q,j)=>q/A[assigned[j]][j])),smooth=prod(F.map((f,j)=>f/O[j]));
  let height=1n;
  for(let i=0;i<r;i++){
   let n=gamma**BigInt(w[i])*prod(A[i]),d=prod(F.filter((_,j)=>assigned[j]===i)),c=gcd(n,d);height*=n/c>d/c?n/c:d/c;
  }
  assert(height<=gamma**BigInt(w.reduce((a,b)=>a+b,0))*smooth*E*E,"residual height");
  counts.residualFactorAllocations++;
 }
 // Abstract decreasing-weight DAG with bounded fan-in: exact integer error recurrence.
 for(let z=0;z<300;z++){
  const g=100000,Delta=1+rnd(15),w=[],k=[],depth=[];
  for(let i=0;i<12;i++){
   let I=i>1&&rnd(3)?[rnd(i),rnd(i)]:[],j=I.length?rnd(2):1+rnd(3),eps=rnd(2*Delta+1)-Delta;
   const a=j*g+I.reduce((s,h)=>s+w[h],0)+eps,b=j+I.reduce((s,h)=>s+k[h],0),d=1+Math.max(0,...I.map(h=>depth[h]));
   assert(I.every(h=>w[h]<a)&&Math.abs(a-b*g)<=2*Delta*(2**d-1),"weight recursion");
   w.push(a);k.push(b);depth.push(d);counts.abstractWeightSteps++;
  }
 }
 return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
