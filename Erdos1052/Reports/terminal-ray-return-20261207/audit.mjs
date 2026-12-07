function audit() {
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  const pow2=n=>1n<<BigInt(n);
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function modpow(a,n,m){let r=1n;for(;n>0n;n>>=1n,a=a*a%m)if(n&1n)r=r*a%m;return r}
  function oddpart(x){let h=0;while(x%2n===0n){x/=2n;h++}return [x,h]}
  function factor(n){let out=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){let k=0;while(n%p===0n){n/=p;k++}if(k)out.push([p,k])}if(n>1n)out.push([n,1]);return out}
  function prime(n){return n>=2n&&factor(n).length===1&&factor(n)[0][1]===1}
  const count={sourceRootControls:0,properCofactors:0,reversePrimeSteps:0,reverseReturnTests:0,explicitCycleSteps:0,modularControls:0,primitiveRootTests:0,actualBalances:0,actualRootControls:0};
  let L=1n, mods=[];
  for(let l=3n;l<=1000n;l+=2n){if(!prime(l))continue;count.primitiveRootTests++;if(factor(l-1n).every(([q])=>modpow(2n,(l-1n)/q,l)!==1n)){let [m]=oddpart(l-1n);L=L/gcd(L,m)*m;mods.push([Number(l),Number(m)]);}}
  let actual=[];
  function source(a,known=false){
    let N=pow2(a)+1n;
    for(let [p] of factor(N)){if(p===5n)continue;
      count.sourceRootControls++;if(known)count.actualRootControls++;
      let C=N/p;
      if(C===1n){check(a===1||(a&(a-1))===0,"prime source exponent");continue}
      let d=1,t=2n%C;while(t!==C-1n){t=t*2n%C;d++;check(d<=a,"half order bound")}
      check(a%d===0&&(a/d)%2===1,"half order");
      if(d<a){count.properCofactors++;check(C===pow2(d)+1n&&prime(BigInt(a/d)),"proper complement");}
      let q=p,k=a,delta=1n,heights=0,returns=[];
      while(q>1n){
        let [z,h]=oddpart(q+1n);
        if(z===5n||!prime(z)||z===2n||k-h<=0)break;
        let [newdelta,hh]=oddpart(C+delta);check(h===hh,"reverse exponent");k-=h;heights+=h;q=z;delta=newdelta;
        check(C*q===pow2(k)+delta&&delta>=1n&&delta<C,"reverse residue");
        check((delta===1n)===(heights%(2*d)===0),"return iff multiple");
        if(delta===1n)returns.push(k);
        count.reversePrimeSteps++;count.reverseReturnTests++;
      }
      if(known)actual.push({a,p:String(p),C:String(C),d,heights,returns});
    }
  }
  for(let a=1;a<=32;a++)source(a);
  for(let a of [2,6,18])source(a,true);
  for(let d of [1,2,3,4,5,8,11,16,32,64,128])for(let t=3;t<=31;t+=2){let x=pow2(d),q=(x**BigInt(t)+1n)/(x+1n);
    for(let j=0;j<d-1;j++){let [z,h]=oddpart(q+1n);check(h===1,"unit block");q=z;count.explicitCycleSteps++}
    let [z,h]=oddpart(q+1n);check(h===d+1&&z===(x**BigInt(t-2)+1n)/(x+1n),"large reverse step");count.explicitCycleSteps++;
  }
  for(let d of [1024,2048,32768,1048576])for(let [l,m] of mods)for(let t=3;t<=101;t+=2){
    let ell=BigInt(l),x=modpow(2n,BigInt(d),ell);
    let p=(modpow(x,BigInt(t),ell)+1n)*modpow((x+1n)%ell,ell-2n,ell)%ell;
    check((p===1n)===(BigInt(t-1)%BigInt(m)===0n),"odd order residue");
    let hit=false,u=1n;for(let j=0;j<l-1;j++){if((u+p-1n)%ell===0n)hit=true;u=u*2n%ell}
    check(hit===(p!==1n),"primitive root obstruction");count.modularControls++;
  }
  function closure(base,a){let P=new Set();function walk(p){let s=String(p);check(!P.has(s),"collision");P.add(s);for(let [q,v] of factor(p+1n))if(q!==2n&&q!==5n){check(v===1,"row multiplicity");walk(q)}}for(let [p,v] of factor(base**BigInt(a)+1n))if(p!==2n&&p!==5n){check(v===1,"source multiplicity");walk(p)}return P}
  for(let [a,e] of [[2,1],[6,1],[18,4]]){let D=closure(2n,a),F=closure(5n,e),P=[...D,...F];check(new Set(P).size===P.length,"source disjoint");let n=pow2(a)*5n**BigInt(e),s=(pow2(a)+1n)*(5n**BigInt(e)+1n);for(let q of P){n*=BigInt(q);s*=BigInt(q)+1n}check(s===2n*n,"actual E");count.actualBalances++}
  return {checks:count,primitivePrimes:mods.map(x=>x[0]),oddOrderLCM:String(L),minimumOddIndex:String(2n*L+1n),ratio:{numerator:String(2n*L+1n),denominator:String(2n*L-1n)},actual,scope:"All finite tests are arithmetic regressions, not H2 witnesses or proofs. Known balances outside H2. Synthetic quotient cycles do not assert primality."};
}
console.log(JSON.stringify(audit(),null,2));
