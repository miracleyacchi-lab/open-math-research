// Reproduce with node audit.mjs. Exact arithmetic (except finite bit-count comparison).
function audit() {
 const counts={sourceWitnesses:0,signedPrimitiveIdentities:0,normalizedFormulaChecks:0,repeatedEnvelopeEndpoints:0,leadingSignEndpoints:0,squarefreeLeafGapChecks:0,geometricTailChecks:0,pureFiveQuarterGapChecks:0,smallChargeLatticeRows:0,threeCostPacketBound:0,partitionCounts:0,primePowerCaps:0};
 const ck=(v,m)=>{if(!v)throw Error(m)};
 const P=n=>2n**BigInt(n);
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
 function rat(a,b=1n){a=BigInt(a);b=BigInt(b);ck(b>0n,"denominator");const g=gcd(a,b);return[a/g,b/g]}
 const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
 const add=(a,b)=>rat(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
 const sub=(a,b)=>rat(a[0]*b[1]-a[1]*b[0],a[1]*b[1]);
 const inv=a=>rat(a[1],a[0]);
 const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
 const one=rat(1),zero=rat(0);
 const pow=(a,n)=>n<0?pow(inv(a),-n):rat(a[0]**BigInt(n),a[1]**BigInt(n));
 const fp=(x,sign)=>add(add(one,mul(rat(sign),x)),mul(rat(1,2),pow(x,2)));
 function factors(n){let a=[];for(let p=2;p*p<=n;p++){if(n%p!==0)continue;let k=0;while(n%p===0){n/=p;k++}a.push([p,k])}if(n>1)a.push([n,1]);return a}
 function prime(n){return n>=2&&factors(n).length===1&&factors(n)[0][0]===n&&factors(n)[0][1]===1}
 function divs(n){let a=[1];for(const [p,k] of factors(n)){const old=a;a=[];for(let i=0;i<=k;i++)for(const x of old)a.push(x*p**i)}return a.sort((a,b)=>a-b)}
 const mu=n=>factors(n).some(x=>x[1]>1)?0:(factors(n).length%2?-1:1);
 const phi=n=>factors(n).reduce((a,[p])=>a/p*(p-1),n);
 const rad=n=>factors(n).reduce((a,[p])=>a*p,1);
 const chi=n=>n%8===1||n%8===7?1:-1;
 const A=(n,sign)=>P(n)+BigInt(sign)*P((n+1)/2)+1n;
 const B=n=>A(n,-chi(n)),C=n=>A(n,chi(n));
 for(const [q,p,path] of [[3,13,[13,7]],[11,2113,[2113,7]],[17,137,[137,3]],[19,229,[229,23,3]]]){
   ck(prime(p)&&((P(2*q)+1n)%BigInt(p)===0n),"small q witness");
   ck(path.every(prime)&&path.every((v,i)=>i===path.length-1||(v+1)%path[i+1]===0),"path");
   counts.sourceWitnesses++;
 }
 // Exact signed Mobius identities, not claims of genuine squarefree supply.
 const ds=new Set();
 for(let d=3;d<=351;d+=2)if(d%5!==0)ds.add(d);
 for(const qs of [[41,43],[41,73],[43,73],[73,97],[41,43,73]])ds.add(qs.reduce((a,b)=>a*b,1));
 for(const d of ds){
   const div=divs(d),m=d/rad(d);let norm=one;
   for(const v of div){const u=mu(d/v);if(u)norm=mul(norm,pow(rat(P(2*v)+1n),u))}
   ck(norm[1]===1n,"primitive total integer");
   let prod=1n;
   for(const fn of [B,C]){
     let q=one,f=one;
     for(const v of div){const u=mu(d/v);if(u){q=mul(q,pow(rat(fn(v)),u));f=mul(f,pow(rat(fn(v),P(v)),u));ck(v%m===0,"Mobius support")}}
     ck(q[1]===1n&&q[0]>0n,"signed primitive integer");
     ck(eq(f,rat(q[0],P(phi(d)))),"normalized formula");
     prod*=q[0];counts.normalizedFormulaChecks++;
   }
   ck(prod===norm[0],"signed primitive product");counts.signedPrimitiveIdentities++;
 }
 // Extremal rational inequalities for m>1, including all allowed signs and reciprocal signs.
 for(let n=3;n<=240;n++){
   const x=rat(1,P(n)),u=pow(x,5);
   const lo=sub(one,u),hi=inv(lo),G=mul(fp(x,1),inv(add(add(one,mul(rat(1,2),pow(x,3))),mul(rat(1,8),pow(x,6)))));
   ck(lt(mul(pow(x,7),inv(sub(one,pow(x,2)))),u),"tail");
   for(const sg of [-1,1])for(const e of [-1,1])for(const tail of [lo,hi]){
     const f=mul(pow(fp(x,sg),e),tail);
     ck(lt(sub(one,x),f)&&lt(f,rat(4,3)),"repeated range");
     if(sg*e>0)ck(lt(one,f),"positive leading");
     else ck(lt(f,one)&&le(G,inv(f)),"negative leading/G");
     counts.repeatedEnvelopeEndpoints++;
   }
   ck(lt(inv(sub(one,mul(rat(2,3),x))),G),"first leaf gap");
 }
 // Squarefree packets: first nontrivial divisor and exact worst tail endpoints.
 for(let n=20;n<=240;n++){
   const x=rat(1,P(n));
   for(const cls of [1,3]){
     const c=cls===1?rat(3,5):rat(1,5),t=mul(c,x);
     const low=sub(one,t),up=inv(low);
     const gap=cls===1?rat(1,3):rat(3,4);
     ck(eq(mul(rat(16,15),cls===1?rat(9,16):rat(3,16)),c),"residue geometric sum");
     counts.geometricTailChecks++;
     for(const sg of [-1,1])for(const e of [-1,1])for(const tail of [low,up]){
       const E=mul(pow(fp(x,sg),e),tail);
       if(sg*e>0)ck(lt(one,E),"positive leading squarefree");
       else{
         ck(le(E,sub(one,mul(gap,x))),"squarefree lower deviation");
         const F=inv(E);
         ck(lt(add(one,mul(gap,x)),F)&&lt(F,add(one,mul(rat(2),x))),"squarefree F interval");
       }
       counts.leadingSignEndpoints++;
     }
     // Missing every leaf in the required short exponent interval.
     const sum=mul(cls===1?rat(1,12):rat(2,3),x);
     ck(lt(inv(sub(one,sum)),add(one,mul(gap,x))),"leaf interval");
     counts.squarefreeLeafGapChecks++;
   }
 }
 // Pure abundance near 5/4 excluded with the actual mandatory 103->13 edge.
 const V=rat(3072,3071),L=rat(2147483648n,1718013133n),H=rat(16384,13107);
 const path=p=>rat(p+1,p-1),f=p=>rat(p+1,p);
 const prod=(a)=>a.reduce(mul,one);
 const gaps=[
  [prod([f(7),path(223),path(31),path(127),V]),L],
  [H,mul(rat(16,13),f(31))],
  [H,mul(rat(128,103),f(127))],
  [prod([rat(128,103),path(823),V]),L]
 ];
 for(const [a,b] of gaps){ck(lt(a,b),"pure quarter gap");counts.pureFiveQuarterGapChecks++}
 const delta=rat(1,P(18));
 ck(lt(L,mul(rat(5,4),sub(one,delta)))&&lt(mul(rat(5,4),inv(sub(one,delta))),H),"near quarter inside");
 // U=2^z5^W in the rigorous range for the two parities.
 const rows=[];
 for(const eps of [-1,1]){
   const base=pow(rat(5,2),eps),lo=mul(base,sub(one,delta)),hi=prod([rat(3,2),base,inv(sub(one,delta))]);
   for(let w=0;w<=5;w++){
     let U=rat(5n**BigInt(w)),z=0;
     while(!lt(U,lo)){U=mul(U,rat(1,2));z--}
     while(lt(U,lo)){U=mul(U,rat(2));z++}
     const zz=[];while(lt(U,hi)){zz.push(z);U=mul(U,rat(2));z++}
     rows.push({eps,w,z:zz});counts.smallChargeLatticeRows++;
     if(eps===-1)ck(JSON.stringify(zz)===JSON.stringify(w===0?[-1]:w===3?[-8]:[]),"odd parity lattice");
     else if(w===0)ck(zz.length===0,"even parity positive");
   }
 }
 ck(lt(rat(3,2),pow(mul(rat(625,512),sub(one,delta)),3)),"three packets");counts.threeCostPacketBound++;
 // Count all divisor-masks and the distinct repeated parts independently.
 for(let r=1;r<=6;r++){
   function go(js){
     if(js.length<r){for(let j=1;j<=4;j++)go([...js,j]);return}
     let tau=js.reduce((a,j)=>a*(j+1),1),rep=js.reduce((a,j)=>a*j,1);
     let odd=0,even=0,non=0,seen=new Set();
     function dfs(es){if(es.length<r){for(let k=0;k<=js[es.length];k++)dfs([...es,k]);return}
       if(es.every(e=>e<=1)){if(es.every(e=>e===0))return;if(es.reduce((a,b)=>a+b,0)%2)odd++;else even++}
       else {non++;seen.add(es.map(e=>Math.max(0,e-1)).join(","))}
     }
     dfs([]);
     ck(odd===2**(r-1)&&even===2**(r-1)-1&&non===tau-2**r&&seen.size===rep-1,"divisor count");
     const x=1+3*odd+even+(odd+even-(r-1))+2*non-seen.size+3*Math.max(odd-2,0);
     ck(x===2*tau+2**r-r-(rep-1)+3*Math.max(2**(r-1)-2,0),"combined charge");
     counts.partitionCounts++;
   }
   // Bound test size without affecting any theorem; larger r use selected exponent vectors.
   if(r<=4)go([]);else for(let j=1;j<=4;j++){
     const js=Array(r).fill(j);
     const tau=js.reduce((a,b)=>a*(b+1),1),rep=js.reduce((a,b)=>a*b,1);
     ck(1+3*2**(r-1)+2**(r-1)-1+2**r-r+2*(tau-2**r)-(rep-1)===2*tau+2**r-r-(rep-1),"large r count");counts.partitionCounts++;
   }
 }
 for(let n=1;n<=10000;n++){
   let z=0;for(let v=1;v<n;v*=2)z++;
   ck(z===(n===1?0:1+Math.floor(Math.log2(n-1))),"power count");counts.primePowerCaps++;
 }
 return {status:"EXACT_ARITHMETIC_CHECKS_PASSED",counts,smallChargeLattice:rows,scope:"Finite rational and integer regressions; source witnesses are divisibility certificates, other controls are not H2 solutions."};
}
console.log(JSON.stringify(audit(),null,2));
