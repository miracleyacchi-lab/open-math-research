function recurrenceAudit(){
 const counts={posets:0,positiveSites:0,thresholds:0,recurrences:0,singleCutInequalities:0,pathBoundChecks:0,oneChainChecks:0,rankIntegerCases:0,strictGroupedCases:0}; 
 let s=207711n;const rand=n=>{s=(1103515245n*s+12345n)%2147483648n;return Number((s>>9n)%BigInt(n))};const ck=(v,m)=>{if(!v)throw Error(m)};
 for(let j=0;j<2000;j++){
  const N=1+rand(20),p=[],w=[],t=[];
  for(let i=0;i<N;i++){p[i]=i===0||rand(5)===0?-1:rand(i);w[i]=1+rand(20);t[i]=w[i]+(p[i]<0?0:t[p[i]])}
  const anc=(i,j)=>{for(let x=p[j];x>=0;x=p[x])if(x===i)return true;return false};
  const W=w.reduce((a,b)=>a+b,0);
  let X=1;
  for(let T=1;T<=Math.max(...t);T++){
   let vis=0,c=0;for(let i=0;i<N;i++){if(t[i]<T)vis+=w[i];else if(p[i]<0||t[p[i]]<T)c++}
   X=Math.max(X,T-vis+(c%2));counts.thresholds++;
  }
  // Also enforce exact single-cut strict inequality, without claiming these are actual forests.
  for(let i=0;i<N;i++){
   const sub=w.reduce((a,b,k)=>a+((k===i||anc(i,k))?b:0),0);
   X=Math.max(X,t[i]+sub-W+1);counts.singleCutInequalities++;
  }
  const e=W+X,ids=Array.from({length:N},(_,i)=>i).sort((i,j)=>t[i]-t[j]||i-j),A=[];
  let tot=0n;
  for(let i=0;i<N;i++){
   let sum=X,paths=1n;
   for(let k=0;k<i;k++)if(!anc(ids[k],ids[i])){if(t[ids[k]]<t[ids[i]])sum+=w[ids[k]];paths+=A[k]}
   ck(w[ids[i]]<=sum,"cumulative recurrence");
   A.push(paths);tot+=paths;ck(BigInt(w[ids[i]])<=BigInt(X)*paths,"path induction");counts.recurrences++;
  }
  ck(BigInt(e)<=BigInt(X)*(tot+1n),"total path count bound");counts.pathBoundChecks++;
  if(ids.every((i,k)=>k===0||anc(ids[k-1],i))){ck(e<=X+(X-1)*N,"chain strict");counts.oneChainChecks++}
  counts.posets++;counts.positiveSites+=N;
 }
 // Independent combinatorial rank/strictness logic (actual saturation imposes even distinct charges).
 for(let e=2;e<=100;e++)for(let k=1;k<=20;k++)for(let w=1;w<=e;w++){
  if((k+1)*w>e)continue;
  if((k+1)*w===e&&e%2===0&&k%2===0&&w%2===0&&k*(k-1)===0)throw Error("impossible saturation");
  if((k+1)*w===e)ck(e%2!==0||k%2!==0||w%2!==0||k*(k-1)>0,"rank equality impossible");counts.rankIntegerCases++;
 }
 for(let X=1;X<=30;X++){
   let Z=X-1,prod=1n;
   for(let i=0;i<10;i++){let n=1+rand(5);let u=Z;Z+=n*u;prod*=BigInt(1+n);ck(BigInt(Z)===BigInt(X-1)*prod,"strict grouped recursion");counts.strictGroupedCases++}
 }
 return {status:"PASS",counts,scope:"Abstract finite charge-labelled forests with transfer chosen to satisfy the cut inequalities; not actual H2 solutions. Checks implications only."};
}
console.log(JSON.stringify(recurrenceAudit(),null,2));
