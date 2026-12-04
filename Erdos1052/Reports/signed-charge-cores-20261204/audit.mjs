// Run node audit.mjs. Integer arithmetic only.
function audit() {
  const count={signedProducts:0,divisorTransports:0,commonDivisorIdentities:0,largeQuotientChecks:0,positiveBaseLeafIntervals:0,smallB3Checks:0,pureMinusControls:0,chargedPureGapCases:0,smallChargedClosures:0,smallChargedAdmissible:0,primitiveRootMemberships:0,coreDivisibilityControls:0,multiplicityOrderControls:0};
  const check=(x,msg)=>{if(!x) throw Error(msg)};
  const P=n=>2n**BigInt(n);
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function gcdN(a,b){while(b){[a,b]=[b,a%b]}return a}
  const divisors=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
  const chi=n=>(n%8===1||n%8===7)?1:-1;
  const half=(n,sign)=>P(n)+BigInt(sign)*P((n+1)/2)+1n;
  const B=n=>half(n,-chi(n)), C=n=>half(n,chi(n));
  const valid=n=>n%2===1&&n%5!==0&&divisors(n).every(d=>d%8===1||d%8===3);
  const mul=(...xs)=>xs.reduce((a,b)=>[a[0]*b[0],a[1]*b[1]],[1n,1n]);
  const ratio=(a,b)=>[BigInt(a),BigInt(b)];
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
  const eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
  const inv=a=>[a[1],a[0]];
  const Fpath=p=>ratio(p+1n,p-1n);
  const Fone=p=>ratio(p+1n,p);
  for(let s=1;s<=1201;s+=2){
    if(!valid(s))continue;
    check(B(s)*C(s)===P(2*s)+1n&&B(s)%5n!==0n&&C(s)%5n===0n&&C(s)%25n!==0n,"signed split");
    check(B(s)%3n===1n&&gcd(B(s),C(s))===1n,"base residue");
    count.signedProducts++;
    const ds=divisors(s);
    for(let d of ds){
      check(B(s)%B(d)===0n&&C(s)%C(d)===0n,"transport");
      count.divisorTransports+=2;
      for(let r of ds){
        let g=gcdN(d,r);
        check(gcd(B(d),B(r))===B(g)&&gcd(C(d),C(r))===C(g),"half gcd");
        count.commonDivisorIdentities+=2;
      }
      if(d===s)continue;
      if(d===3){
        const R=ratio(B(s),B(d)*P(s-d));
        check(lt(ratio(1,2),R)&&lt(R,ratio(2,3)),"B3 interval");
        check(lt(mul(R,ratio(39,32)),ratio(1,1)),"B3 cap");
        count.smallB3Checks++;
      }
      if(d<7)continue;
      const xden=P((d-1)/2);
      for(const [fun,sign] of [[B,-chi(d)],[C,chi(d)]]){
        const R=ratio(fun(s),fun(d)*P(s-d));
        check(lt(ratio(xden-1n,xden),R)&&lt(R,ratio(xden,xden-1n)),"large ratio");
        check(lt(ratio(1,2),R)&&lt(mul(R,ratio(3,2)),ratio(2,1)),"dyadic interval");
        count.largeQuotientChecks++;
        if(sign===-1) check(lt(ratio(1,1),R),"minus grows");
        else{
          const F=inv(R);
          check(lt(ratio(3n*xden,3n*xden-2n),F)&&lt(F,ratio(xden,xden-1n)),"forced leaf interval");
          count.positiveBaseLeafIntervals++;
        }
      }
    }
  }
  // The archived pure-minus unary obstruction, independently checked at its residue endpoints.
  for(let m=4;m<=1000;m+=4){
    const z=P(m);
    if(m%5===0){
      const y=P(m/5), f=y*y-y+1n,q=z*z-z+1n;
      check(f>1n&&q>f&&q%f===0n,"minus factor");
    }else{
      const j=({4:1,8:4,12:5,16:4})[m%20];
      check(j<m,"index");
      for(let i=0;i<=j;i++){
        let q=P(m-i)*(z-1n)+1n;
        check(q%2n===1n&&q%5n===1n,"minus labels");
        if(i===j)check(q>11n&&q%11n===0n,"minus composite");
      }
    }
    count.pureMinusControls++;
  }
  // Earlier charged-half Wc=1 exclusion, exact rational comparisons, m>=16.
  const V=ratio(3072,3071), low=ratio(2147483648,1718013133), high=ratio(16384,13107);
  check(eq(low,mul(ratio(5,4),ratio(2n**33n,2n**33n+2n**17n+1n))),"low bound");
  check(eq(high,mul(ratio(5,4),ratio(65536,65535))),"high bound");
  const comparisons=[
    [mul(Fone(7n),Fpath(223n),Fpath(31n),Fpath(127n),V),low],
    [high,mul(ratio(16,13),Fone(31n))],
    [high,mul(ratio(128,103),Fone(127n))],
    [mul(ratio(128,103),Fpath(823n),V),low],
    [mul(ratio(16,13),Fpath(1663n),Fone(127n),Fpath(3301n),V),low]
  ];
  for(const [a,b] of comparisons){check(lt(a,b),"pure charged gap");count.chargedPureGapCases++;}
  function factor(n){
    const org=n, out=[];for(let q=2n;q*q<=n;q+=(q===2n?1n:2n)){
      if(n%q!==0n)continue;let k=0;while(n%q===0n){n/=q;k++}out.push([q,k]);
    }
    if(n>1n)out.push([n,1]);
    check(out.reduce((a,[p,k])=>a*p**BigInt(k),1n)===org,"factor product");return out;
  }
  function closure(Q){
    let seen=new Set(), stack=[], W=0,H=0;
    for(let [p,k] of factor(Q)){
      if(p===5n){W+=k;continue}
      if(p===2n||k!==1)return null;
      stack.push(p);
    }
    while(stack.length){
      const p=stack.pop();
      if(p<=5n||p%3n!==1n||seen.has(p.toString()))return null;
      seen.add(p.toString());
      for(let [q,k] of factor(p+1n)){
        if(q===2n)H+=k;else if(q===5n)W+=k;else{
          if(k!==1)return null;
          stack.push(q)
        }
      }
    }
    return {W,H,vertices:seen.size};
  }
  const small=[];
  for(let m=3;m<16;m++){
    let s=2*m+1;
    if(!valid(s))continue;
    const cfg=closure(C(s));
    count.smallChargedClosures++;
    if(cfg){count.smallChargedAdmissible++;check(cfg.W>1,"charged half not pure");}
    small.push({s,chargedClosure:cfg});
  }
  function modpow(a,b,p){let r=1n;while(b>0n){if(b&1n)r=r*a%p;a=a*a%p;b>>=1n;}return r}
  // Direct prime-factor membership in the two signed sources; not actual complete balances.
  for(let s=1;s<=33;s+=2){
    if(!valid(s))continue;
    for(const fun of [B,C]){
      for(const [p,k] of factor(fun(s))){
        if(p===5n)continue;
        const ds=divisors(s).filter(d=>modpow(2n,BigInt(2*d),p)===p-1n);
        check(ds.length>0,"order divisor");
        const dp=ds[0];
        check(modpow(2n,BigInt(4*dp),p)===1n,"order");
        // Test full order by every proper divisor (small exponent only).
        check(divisors(4*dp).filter(d=>d<4*dp).every(d=>modpow(2n,BigInt(d),p)!==1n),"minimal order");
        for(let d of divisors(s)){
          check((fun(d)%p===0n)===(d%dp===0),"exact membership");
          count.primitiveRootMemberships++;
        }
      }
    }
  }
  // Exact finite combinatorial controls of the proof that missing primes cannot span two branches.
  for(let d=1;d<=100;d++){
    for(let k=2;k<=300;k++){
      const qs=factor(BigInt(k)).map(x=>Number(x[0]));
      if(qs.length>=2){
        check(gcdN(d*qs[0],d*qs[1])===d,"disjoint quotient indices");
        count.coreDivisibilityControls++;
      }
    }
  }
  // Periodic divisibility of the candidate Mersenne exponents, including the q=h0 case.
  for(let d=9;d<=401;d+=8){
    const h=(d+1)/2;
    if(factor(BigInt(h)).length!==1||factor(BigInt(h))[0][1]!==1)continue;
    for(let q of [3,17,41,73,89,97,h]){
      const base=q===h?1:0, ell=BigInt((d*(base===1?q:1)+1)/2);
      if(ell<=1n||factor(ell).length!==1||factor(ell)[0][1]!==1)continue;
      if(BigInt(q)%ell===0n)continue;
      let o=1,x=BigInt(q)%ell;
      while(x!==1n){x=x*BigInt(q)%ell;o++;}
      check(o<Number(ell),"order bound");
      let j=base+o, hj=(BigInt(d)*BigInt(q)**BigInt(j)+1n)/2n;
      check(hj>ell&&hj%ell===0n,"Mersenne exponent obstruction");
      count.multiplicityOrderControls++;
    }
  }
  return {status:"EXACT_CHECKS_PASSED",counts:count,smallChargedHalves:small,scope:"Signed identities, finite arithmetic inequalities, small local closure controls and modular order checks; not actual H2 solutions."};
}
console.log(JSON.stringify(audit(),null,2));
