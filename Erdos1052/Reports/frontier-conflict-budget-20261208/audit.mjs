// Exact finite arithmetic; no H2 existence or finiteness inference from tests.
function audit(){
 const prod=a=>a.reduce((x,y)=>x*y,1n),mod=(a,p)=>((a%p)+p)%p;
 function strip(n,p){let k=0;while(n%p===0n){n/=p;k++;}return [n,k];}
 function chi(n){for(const p of [2n,3n,5n])n=strip(n,p)[0];return n%3n===1n?1:-1;}
 function ck(c,m){if(!c)throw Error(m);}
 const counts={exactE:0,downwardCuts:0,frontierFactorPartitions:0,orderedCutSignatures:0,syntheticConflictControls:0};
 for(const [a,e,list] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
   const P=list.map(BigInt),Q=(2n**BigInt(a)+1n)*(5n**BigInt(e)+1n);
   ck(Q*prod(P.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(P),"E");
   const pa=P.map(p=>P.findIndex(r=>(r+1n)%p===0n));
   ck(pa.every((j,i)=>j>=0?P[j]>P[i]&&Q%P[i]!==0n:Q%P[i]===0n),"parent");
   counts.exactE++;
   for(let mask=0;mask<(1<<P.length);mask++){
     if(pa.some((j,i)=>j>=0&&(mask&(1<<j))&&!(mask&(1<<i))))continue;
     const T=P.filter((p,i)=>(mask&(1<<i))&&(pa[i]<0||!(mask&(1<<pa[i]))));
     let num=Q*prod(P.filter((p,i)=>!(mask&(1<<i))).map(p=>p+1n)),den=prod(P.filter((p,i)=>!(mask&(1<<i))));
     ck(num%den===0n,"cut integer");
     const L=num/den;
     let z=L;for(const p of [2n,5n])z=strip(z,p)[0];
     ck(z===prod(T),"frontier");
     const v3=strip(L,3n)[1],sg=chi(L);
     ck(v3+(sg===-1?1:0)<=1,"resource");
     if(a%2||e%2)ck(sg===1,"odd branch");
     for(let j=0;j<(1<<T.length);j++){
       const A=prod(T.filter((p,i)=>j&(1<<i))),B=prod(T.filter((p,i)=>!(j&(1<<i))));
       ck(v3+(chi(A)===-1?1:0)+(chi(B)===-1?1:0)<=1,"partition");
       counts.frontierFactorPartitions++;
     }
     counts.downwardCuts++;
   }
   let states=[0],phase=0;
   for(const y of P){
     const T=P.filter((p,i)=>p<=y&&(pa[i]<0||P[pa[i]]>y));
     const v=prod(T),state=strip(v,3n)[1]?1:chi(v)===-1?2:0;
     if(state!==states.at(-1)){states.push(state);counts.orderedCutSignatures++;}
   }
   ck(states.join(",").match(/^(0)(,1)?(,2)?(,0)?$/),"ordered signature");
 }
 // Explicit synthetic ordinary frontiers: 11 and 17 both supply 3, and 11 and 3 conflict.
 for(const [T,expect] of [[[11,17],false],[[11,3],false],[[11,7],true],[[3,7],true]]){
   let used=new Set(),ok=true;
   function visit(p){if(used.has(p)){ok=false;return;}used.add(p);let n=p+1;for(let q=2;q<=n;q++){if(n%q===0){let k=0;while(n%q===0){n/=q;k++;}if(q!==2&&q!==5){if(k!==1)ok=false;visit(q);}}}}
   T.forEach(visit);ck(ok===expect,"synthetic closure");counts.syntheticConflictControls++;
 }
 // Q = Phi_{2K} for K=11*13*19. Independent of numerical exponent sizes.
 const K=11*13*19;
 function mulPlus(a,k){let b=Array(a.length+k).fill(0n);a.forEach((v,i)=>{b[i]+=v;b[i+k]+=v;});return b;}
 function divPlus(a,k){let r=a.slice(),b=Array(a.length-k).fill(0n);for(let i=r.length-1;i>=k;i--){const v=r[i];b[i-k]=v;r[i]-=v;r[i-k]-=v;}ck(r.every(v=>v===0n),"exact binomial division");return b;}
 let Q=[1n];for(const k of [K,11,13,19])Q=mulPlus(Q,k);for(const k of [1,143,209,247])Q=divPlus(Q,k);
 let d=Q.length-1;ck(d===2160&&Q[d]===1n&&Q[0]===1n,"degree");
 function residues(a,b,p){let pw=1n,powers=[];for(const c of a){powers.push(pw);pw=pw*b%p;}let out=Array(a.length),v=0n;for(let j=a.length-1;j>=0;j--){v=mod(v+a[j]*powers[j],p);out[j]=v;}return out;}
 const R4=residues(Q,4n,9n),R7=residues(Q,7n,9n),R8=residues(Q,1n,8n);
 let prev=-1,valid=[],all9=[],all9v8=[];
 for(let j=0;j<=d;j++){if(Q[j]!==0n){if(j>0&&Q[prev]<0n){valid.push(j);if(R4[j]===0n&&R7[j]===0n){all9.push(j);if(R8[j]===0n)all9v8.push(j);}}prev=j;}}
 ck(valid.length===825&&all9.length===29&&all9v8.length===17,"counts");
 // Monic companion by exact long division; modular gcd certifies rational coprimality.
 let comp=Array(K-d+1).fill(0n),remainder=Array(K+1).fill(0n);remainder[0]=remainder[K]=1n;
 for(let i=K;i>=d;i--){const v=remainder[i];comp[i-d]=v;if(v)for(let j=0;j<=d;j++)remainder[i-d+j]-=v*Q[j];}
 ck(remainder.every(v=>!v),"companion");
 function gcdDeg(a,b,p){
  function clean(a){while(a.length&&a.at(-1)===0n)a.pop();return a;}
  a=clean(a.map(v=>mod(v,p)));b=clean(b.map(v=>mod(v,p)));
  while(b.length){let r=a.slice(),lc=b.at(-1),inv=1n;while(inv*lc%p!==1n)inv++;
   for(let i=r.length-1;i>=b.length-1;i--){let v=mod(r[i]*inv,p);if(v)for(let j=0;j<b.length;j++)r[i-b.length+1+j]=mod(r[i-b.length+1+j]-v*b[j],p);}
   a=b;b=clean(r);
  }return a.length-1;
 }
 let coprimeWitness=[];
 for(const j of all9v8){for(const p of [3n,5n,7n])if(gcdDeg(Q.slice(j),comp,p)===0){coprimeWitness.push([j,Number(p)]);break;}}
 // Since x^j is coprime to companion (constant1), gcd test on truncated coefficient tail suffices.
 ck([1297,1301,1772,1942,1948].every(j=>coprimeWitness.some(x=>x[0]===j)),"high-index witnesses");
 return {counts,K,d,validTruncations:valid.length,all9,all9v8,coprimeWitness,highIndexSurvivors:coprimeWitness.filter(([j])=>j>d/2).map(([j,p])=>({j,p,scale:[d-j,d-j+1]}))};
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
