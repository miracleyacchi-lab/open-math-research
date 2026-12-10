function audit(){
  const cnt={}; const inc=(k,n=1)=>cnt[k]=(cnt[k]??0)+n;
  const as=(x,m)=>{if(!x)throw Error(m)};
  const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
  const mn=(...x)=>x.reduce((a,b)=>a<b?a:b);
  const mx=(a,b)=>a>b?a:b;
  const abs=x=>x<0n?-x:x;
  const prod=x=>x.reduce((a,b)=>a*b,1n);
  const prime=x=>{if(x<2n)return false;if(x%2n===0n)return x===2n;for(let t=3n;t*t<=x;t+=2n)if(x%t===0n)return false;return true};
  let seed=1052;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  function gen(beta,C,B,U,Ri){
    const m=B.length,A=prod(B),R=prod(Ri),Q=C*A;
    if(gcd(Q,beta)!==1n)return;
    let Z=1n;while(Z*beta<=Q)Z*=beta;
    const d=Q-Z;if(d<=0n||d>=Z)return;
    const ps=B.map((b,i)=>U[i]*b-Ri[i]);if(ps.some(p=>p<=0n))return;
    const f=C*prod(ps)-Z*prod(U);if(f<=0n)return;
    const sign=m%2?-1n:1n;
    as(B.every((b,i)=>U[i]*b*d>Ri[i]*Q),"individual positivity");
    const M=mn(Z,...U);
    as((A*f-sign*R*d)%M===0n,"full cut");
    as((f-sign*C*R)%mn(...U)===0n,"constant residue");
    inc("positive_affine");
    if(A*f===sign*R*d||f===sign*C*R){inc("degenerate_full");return}
    let s=U.indexOf(mn(...U)),P=A/B[s],RR=R/Ri[s],ds=U[s]*d-C*P*Ri[s];
    as(ds>0n&&gcd(P,ds)===1n,"singleton");
    const M2=mn(Z*U[s],...U.filter((_,i)=>i!==s));
    as((P*f+sign*RR*ds)%M2===0n,"remaining cut");
    if(P*f===-sign*RR*ds){inc("degenerate_remaining");return}
    as(Q<d*A*(A*f+R*d),"first bound");
    as(Q<mx(4n*d**3n*f**3n,20n*R**6n*d**7n*f),"general bound");
    inc("general_bound");if(m>2)inc("three_plus_components");
    if(C*R>=f)inc("large_CR");else inc("small_CR");
    if(m===2){
      as(Q<mx(2n*d**3n*f**3n,2n*R**4n*d**7n*f),"two track bound");
      inc("two_track_bound");
      if(C*R>f)as(Q<2n*R*d||A*Ri[s]<R**2n*d**3n,"two track sharper cut");
    }
  }
  for(let t=0;t<120000;t++){
    let beta=[2n,3n,5n,7n][rand(4)],m=2+rand(5);
    const B=[],U=[],R=[];
    for(let i=0;i<m;i++){let b=BigInt(2+rand(80));while(gcd(b,beta)!==1n)b++;B.push(b);U.push(beta**BigInt(rand(13)));R.push(BigInt(1+rand(80)))}
    let C=BigInt(1+rand(80));while(gcd(C,beta)!==1n)C++;
    gen(beta,C,B,U,R);
  }
  const qs=[3n,5n,7n,11n,13n,17n,19n,23n];
  for(const q of qs)for(const r of qs){if(q===r)continue;
    for(const C of [1n,3n,5n,7n,9n,11n,17n,31n]){
      let Q=C*q*r,Z=1n;while(2n*Z<=Q)Z*=2n;const d=Q-Z;
      for(let h=1;h<=6;h++)for(let j=1;j<=6;j++)for(let l=1;l<=6;l++)for(const decorated of [false,true]){
        let H=2n**BigInt(h),J=2n**BigInt(j),L=2n**BigInt(l),U=H*L,b=decorated?q:1n,B=q/b,R=L*b+1n;
        const p=H*B-1n,s=U*q-R,t=J*r-1n,f=C*s*t-Z*U*J;
        if(p<=1n||s<=p||t<=1n||f<=0n)continue;
        const E=J*d-C*q,D0=U*d-R*C*r,d2=H*E-b*C*t;
        as(E>0n&&D0>0n&&d2>0n,"mixed positivity");
        as(E*D0===C*R*Z+d*f,"cancellation");
        as(t*D0===U*Z+r*f,"cross identity");
        as(B*d2+E===H*B*E-J*Z,"first intermediate");
        as(q*f+R*E===U*q*E-R*J*Z,"final intermediate");
        as(f===L*d2-C*t,"last row");
        const M=mn(H,J*Z),M2=mn(U,J*Z);
        as((B*d2+E)%M===0n&&(q*f+R*E)%M2===0n,"mixed modular");
        if(f<C*J*r){
          inc("small_j_criterion_profiles");
          as(!(32n*b*E<M&&4n*q*f<M),"small j criterion");
        }
        if(C>f&&J>L){
          as((C-f)%L===0n,"last congruence");
          const w=(C-f)/L;
          if(!decorated){as((f+w)%mn(L,H,J/L)===0n,"pure quotient congruence");inc("pure_quotient")}
          else {as((q*f+w)%mn(L,H,J/L,Z)===0n,"decorated quotient congruence");inc("decorated_quotient")}
        }
        if(decorated&&L*q>8n*d&&d*f<Z&&2n*d*d<Z){
          as(J<17n*C*q,"decorated J upper");inc("decorated_J_upper");
        }
        inc("mixed_profiles");
        if(prime(p)&&prime(s)&&prime(t)&&new Set([q,r,p,s,t]).size===5){inc(decorated?"decorated_prime":"pure_prime");gen(2n,C,[q,r],[U,J],[R,1n])}
      }
    }
  }
  const b=25001,u=129000;
  as(4*173000+7*b+u<1000000,"offset margin");
  as(2*397000+3*b+u<1000000,"pure j margin");
  as(2*450000+3*b<1000000,"decorated j margin");
  as(590000-172000<1000000,"cofactor scale");
  const sum=1000000-2*b-3*20000;
  as(sum===889998&&sum-590000>290002&&sum/2-b>290002&&1000000-b-20000-590000>290002,"small singleton margins");
  inc("rational_margin_groups",5);
  return Object.fromEntries(Object.entries(cnt).sort(([a],[b])=>a.localeCompare(b)));
}
console.log(JSON.stringify(audit()));
