// Exact BigInt checks: known E outside H2, fixed polynomial example, not a general proof.
function audit(){
 const prod=a=>a.reduce((x,y)=>x*y,1n), mod=(a,p)=>((a%p)+p)%p;
 const assert=(v,m)=>{if(!v)throw Error(m)};
 function val(n,p){let k=0;while(n%p===0n){n/=p;k++}return k;}
 function ordinary(n){for(const p of [2n,5n])n/=p**BigInt(val(n,p));return n;}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 let counts={actualE:0,cuts:0,orderedPairs:0,orderedTriples:0,closureRepresentativeChecks:0,newFrontierPrimeChecks:0,valuationBudgetChecks:0};
 for(const [a,e,l] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
  const S=l.map(BigInt),N=(2n**BigInt(a)+1n)*(5n**BigInt(e)+1n);
  assert(N*prod(S.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(S),"E");counts.actualE++;
  const par=S.map(q=>S.findIndex(p=>(p+1n)%q===0n));
  for(let i=0;i<S.length;i++)assert(par[i]===-1?N%S[i]===0n:S[par[i]]>S[i]&&N%S[i]!==0n,"parent");
  const cuts=[0n,...S].sort((a,b)=>a<b?-1:a>b?1:0).map(y=>{
   const A=S.filter(p=>p<=y),U=S.filter(p=>p>y);
   const T=S.filter((p,i)=>p<=y&&(par[i]<0||S[par[i]]>y));
   const n=N*prod(U.map(p=>p+1n)),d=prod(U);assert(n%d===0n,"integral cut");
   const L=n/d;assert(ordinary(L)===prod(T),"frontier");counts.cuts++;
   const rep=S.map((q,i)=>{if(q>y)return -1;while(par[i]>=0&&S[par[i]]<=y)i=par[i];assert(T.includes(S[i]),"representative");return i;});
   return {y,A,U,T,L,rep};
  });
  for(let i=0;i<cuts.length;i++)for(let j=i;j<cuts.length;j++){
   const I=cuts[i],J=cuts[j],newT=J.T.filter(p=>!I.T.includes(p)),oldT=I.T.filter(p=>!J.T.includes(p)),band=J.A.filter(p=>p>I.y);
   assert(gcd(ordinary(I.L),ordinary(J.L))===prod(I.T.filter(p=>J.T.includes(p))),"gcd");
   for(const p of newT){assert(p>I.y&&p<=J.y&&I.U.includes(p),"arrival");counts.newFrontierPrimeChecks++;}
   assert(I.L*prod(band)===J.L*prod(band.map(p=>p+1n)),"band ratio");
   assert(val(I.L,2n)-val(J.L,2n)===band.reduce((s,p)=>s+val(p+1n,2n),0)&&val(I.L,2n)-val(J.L,2n)>=newT.length,"dyadic capacity");counts.valuationBudgetChecks++;
   const G=gcd(ordinary(I.L),ordinary(J.L));assert(ordinary(I.L)/G===prod(oldT)&&ordinary(J.L)/G===prod(newT),"reduced frontiers");
   for(let h=0;h<S.length;h++)if(I.rep[h]>=0){
    let k=I.rep[h];while(k!==J.rep[h]&&k>=0)k=par[k];
    assert(k>=0,"monotonic representative");counts.closureRepresentativeChecks++;
   }
   counts.orderedPairs++;
   for(let k=j;k<cuts.length;k++){
    assert(I.T.filter(p=>cuts[k].T.includes(p)).every(p=>J.T.includes(p)),"interval");
    assert(gcd(ordinary(I.L),ordinary(cuts[k].L))===gcd(gcd(ordinary(I.L),ordinary(cuts[k].L)),ordinary(J.L)),"gcd interval");counts.orderedTriples++;
   }
  }
 }
 function mulPlus(a,k){let b=Array(a.length+k).fill(0n);a.forEach((v,i)=>{b[i]+=v;b[i+k]+=v;});return b;}
 function divPlus(a,k){let r=a.slice(),b=Array(a.length-k).fill(0n);for(let i=r.length-1;i>=k;i--){let v=r[i];b[i-k]=v;r[i]-=v;r[i-k]-=v;}assert(r.every(v=>v===0n),"exact plus quotient");return b;}
 const K=2717;let Q=[1n];for(const k of [K,11,13,19])Q=mulPlus(Q,k);for(const k of [1,143,209,247])Q=divPlus(Q,k);
 const d=Q.length-1;assert(d===2160,"degree");
 let c=Array(K-d+1).fill(0n),r=Array(K+1).fill(0n);r[0]=r[K]=1n;
 for(let i=K;i>=d;i--){let v=r[i];c[i-d]=v;if(v)for(let j=0;j<=d;j++)r[i-d+j]-=v*Q[j];}
 assert(r.every(v=>v===0n),"companion");
 function gcdDeg(a,b,p){
  function clean(a){while(a.length&&a.at(-1)===0n)a.pop();return a;}
  a=clean(a.map(v=>mod(v,p)));b=clean(b.map(v=>mod(v,p)));
  while(b.length){let r=a.slice(),lc=b.at(-1),inv=1n;while(inv*lc%p!==1n)inv++;for(let i=r.length-1;i>=b.length-1;i--){let v=mod(r[i]*inv,p);if(v)for(let j=0;j<b.length;j++)r[i-b.length+1+j]=mod(r[i-b.length+1+j]-v*b[j],p);}a=b;b=clean(r);}
  return a.length-1;
 }
 function evalMod(a,x,p){let v=0n;for(let i=a.length-1;i>=0;i--)v=mod(v*x+a[i],p);return Number(v);}
 function remX2plus1(a){let r=a.slice();for(let i=r.length-1;i>=2;i--)r[i-2]-=r[i];return r.slice(0,2).map(Number);}
 const info=[1950,1251].map(j=>{
  const F=Q.slice(j);let i=j-1;while(Q[i]===0n)i--;
  assert(F[0]!==0n&&Q[i]<0n,"truncation condition");
  const k=d-i,info={j,k,b:d-j,scaleInterval:[d-j,k],v8:evalMod(F,1n,8n),v9at4:evalMod(F,4n,9n),v9at7:evalMod(F,7n,9n),companionGcdMod3:gcdDeg(F,c,3n),remainderX2plus1:remX2plus1(F)};
  assert(info.v8===0&&info.v9at4!==0&&info.v9at7!==0&&info.companionGcdMod3===0,"prior partial filters");return info;
 });
 assert(info[0].remainderX2plus1.some(x=>x!==0)&&info[1].remainderX2plus1.every(x=>x===0),"new factor");
 assert(info[0].k===211&&info[1].k===910&&2<info[0].k,"degree obstruction");
 return {counts,example:{K,d,info,arrivalDegree:2,previousHighScale:211,companionGcdMod3:0},scope:"Arithmetic regression only; no H2 solution or claim these candidates individually survive all prior filters."};
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
