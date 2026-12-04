function audit(){
  const pow=(b,n)=>BigInt(b)**BigInt(n), sum=a=>a.reduce((x,y)=>x+y,0), prod=a=>a.reduce((x,y)=>x*y,1);
  const ck=(b,msg)=>{if(!b)throw Error(msg)};
  let seed=105220261204n;
  const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  const counts={groupPartitions:0,groupIdentities:0,degreeIdentities:0,multiplicityBounds:0,normalizationBounds:0,geometricLogBudgets:0,negativeLatticeControls:0,negativeBinaryHits:0,negativeFiveHits:0,abstractTransferProfiles:0,allPairDeterminants:0,positivePairDeterminants:0,gcdDivisibilities:0,exactPositiveBudgets:0,onePointOneBudgets:0,negativeCapacityControls:0,inheritedChargeCountControls:0,knownExactBalances:0,actualPacketPartitions:0,actualCoupledControls:0,nearProductScaleControls:0};
  function f(n){let a=[];for(let q=2;q*q<=n;q++){if(n%q)continue;let j=0;while(n%q===0){n/=q;j++}a.push([q,j])}if(n>1)a.push([n,1]);return a}
  const phi=n=>f(n).reduce((z,[q])=>z/q*(q-1),n);
  const rad=n=>prod(f(n).map(([q])=>q));
  const divisors=n=>f(n).reduce((a,[q,j])=>a.flatMap(d=>Array.from({length:j+1},(_,k)=>d*q**k)),[1]).sort((a,b)=>a-b);
  const mu=n=>f(n).some(([q,j])=>j>1)?0:(f(n).length%2?-1:1);
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const bit=n=>n.toString(2).length;
  function cyclo(beta,B,d){
    let A=1n,C=1n;
    for(const v of divisors(d)){const z=pow(beta,B*v)+1n,m=mu(d/v);if(m===1)A*=z;else if(m===-1)C*=z}
    ck(A%C===0n,"integer cyclotomic quotient");
    return A/C;
  }
  function groups(beta,b,u,selected){
    const fac=f(u),S=new Set(selected);
    let g=[{B:b,d:1,orig:[1]}];
    for(const [q,j] of fac){
      const opts=S.has(q)?[{b:q,d:1,orig:[1,q]},...Array.from({length:j-1},(_,i)=>({b:1,d:q**(i+2),orig:[q**(i+2)]}))]:
        Array.from({length:j+1},(_,i)=>({b:1,d:q**i,orig:[q**i]}));
      g=g.flatMap(x=>opts.map(y=>({B:x.B*y.b,d:x.d*y.d,orig:x.orig.flatMap(z=>y.orig.map(w=>w*z))})));
    }
    let Q=1n,D=0,Mcount=new Map(),sumNegNum=0n;
    for(const x of g){
      x.Q=cyclo(beta,x.B,x.d);x.D=x.B*phi(x.d);x.M=x.B*x.d/rad(x.d);x.denom=pow(beta,x.D);
      const actual=x.orig.reduce((a,d)=>a*cyclo(beta,b,d),1n);
      ck(actual===x.Q,"paired factor identity");counts.groupIdentities++;
      ck(x.D===sum(x.orig.map(d=>b*phi(d)))&&x.D>=x.M,"degree");counts.degreeIdentities++;
      Q*=x.Q;D+=x.D;Mcount.set(x.M,(Mcount.get(x.M)||0)+1);
      if(selected.length){
        ck(7n*x.Q>=6n*x.denom&&6n*x.Q<=7n*x.denom,"f envelope");
        if(x.Q<x.denom)ck((x.denom-x.Q)*pow(beta,x.M)<2n*x.denom,"negative normalized gap");
        counts.normalizationBounds++;
        for(let j=1;j<=28;j++){
          const z=pow(5,j);
          if(beta===2){
            const y=bit(z);
            if(z*x.denom>=x.Q*pow(2,y)&&z<pow(2,y)){
              ck(z>pow(2,x.M-2),"negative binary threshold");
              counts.negativeBinaryHits++;
            }
          }else{
            const h=bit(z)-1;
            if(pow(2,h)*x.denom>=x.Q*z&&pow(2,h)<z){
              ck(j>=x.M,"negative five threshold");counts.negativeFiveHits++;
            }
          }
          counts.negativeLatticeControls++;
        }
      }
    }
    ck(Q===pow(beta,b*u)+1n&&D===b*u,"full partition");counts.groupPartitions++;
    ck(g.length===prod(fac.map(([q,j])=>S.has(q)?j:j+1)),"group count");
    const allOrig=g.flatMap(x=>x.orig).sort((a,b)=>a-b);
    ck(JSON.stringify(allOrig)===JSON.stringify(divisors(u)),"disjoint exhaustive groups");
    if(selected.length){
      const P=prod(selected),M0=b*P,maxM=Math.max(...g.map(x=>x.M));
      for(const [M,n] of Mcount){ck(M%M0===0&&n<=2**fac.length,"effective exponent multiplicity");counts.multiplicityBounds++}
      const den=pow(beta,maxM);
      for(const x of g)sumNegNum+=pow(beta,maxM-x.M);
      ck(sumNegNum*(pow(beta,M0)-1n)<=BigInt(2**fac.length)*den,"geometric normalization budget");counts.geometricLogBudgets++;
    }
    return g;
  }
  const odds=[3,5,7,9,11,15,21,25,27,33,35,45,49,63,75,81,105,125,135,147,175,189,225,231,315];
  for(const beta of [2,5])for(const b of [1,2,4])for(const u of odds){
    const primes=f(u).map(x=>x[0]),r=primes.length;
    for(let mask=1;mask<2**r;mask++){
      if(!(mask&(1<<(r-1))))continue;
      const S=primes.filter((_,i)=>mask&(1<<i)),g=groups(beta,b,u,S);
      for(let t=0;t<5;t++){
        const X=1+rnd(300),m=g.map(x=>x.M).sort((a,b)=>a-b),pick=m.filter(()=>rnd(2)===0);
        const cost=sum(pick.map(x=>beta===2?x-2:x));
        let cap=0,acc=0;
        for(const v of m){const next=acc+(beta===2?v-2:v);if(beta===2?3*next>=7*X:next>X)break;acc=next;cap++}
        if(beta===2?3*cost<7*X:cost<=X)ck(pick.length<=cap,"sorted negative count capacity");
        counts.negativeCapacityControls++;
      }
    }
  }
  function coupled(X,Y,B,F){
    ck(sum(B.map(a=>a.x))===X&&sum(B.map(a=>a.y))===Y&&sum(F.map(a=>a.z))===X&&sum(F.map(a=>a.h))===Y+1,"transfer vectors");
    const ratB=a=>[pow(5,a.x)*pow(2,Math.max(0,-a.y)),pow(2,Math.max(0,a.y))];
    const ratF=a=>[pow(2,a.h),pow(5,a.z)];
    const positiveB=B.filter(a=>a.x>0&&ratB(a)[0]>ratB(a)[1]),positiveF=F.filter(a=>ratF(a)[0]>ratF(a)[1]);
    let Dall=0,Dgood=0,gcdgood=0;
    for(const a of B)for(const b of F){Dall+=a.x*b.h-b.z*a.y;counts.allPairDeterminants++}
    ck(Dall===X,"determinant total");
    for(const a of positiveB)for(const b of positiveF){
      let D=a.x*b.h-b.z*a.y,g=gcd(a.x,b.z);
      ck(D>=g&&D%g===0,"positive determinant and gcd");Dgood+=D;gcdgood+=g;counts.positivePairDeterminants++;counts.gcdDivisibilities++;
    }
    ck(gcdgood>=positiveB.length*positiveF.length&&gcdgood<=Dgood,"weighted product");
    let n=1n,d=1n;
    for(const [a,b] of [...B.map(ratB),...F.map(ratF)])if(a<b){n*=a;d*=b}
    ck(pow(2,Dgood)*pow(n,X)<=pow(2n*d,X),"exact positive determinant budget");
    counts.exactPositiveBudgets++;
    if(2n*pow(n,10)>pow(d,10)){ck(10*Dgood<11*X,"1.1 determinant budget");counts.onePointOneBudgets++}
    return {Dgood,gcdgood};
  }
  function split(X,k){let a=Array(k).fill(1);for(let i=k;i<X;i++)a[rnd(k)]++;return a}
  for(let it=0;it<1800;it++){
    const X=1+rnd(65),Y=bit(pow(5,X))-1,nb=1+rnd(Math.min(8,X)),nf=1+rnd(Math.min(8,X));
    const B=split(X,nb).map(x=>({x,y:bit(pow(5,x))-1}));
    const F=split(X,nf).map(z=>({z,h:bit(pow(5,z))}));
    let d=Y-sum(B.map(x=>x.y));for(let j=0;j<d;j++)B[rnd(nb)].y++;
    d=sum(F.map(x=>x.h))-Y-1;
    for(let j=0;j<d;j++){const i=rnd(nf);if(F[i].h>1)F[i].h--;else {const k=F.findIndex(x=>x.h>1);ck(k>=0,"h capacity");F[k].h--}}
    if(it%5===0){B.push({x:0,y:-1});B[0].y++}
    coupled(X,Y,B,F);counts.abstractTransferProfiles++;
  }
  // Exhaust the inherited counting simplification T - tau(s/rad(s)) >= omega(s).
  for(let i=0;i<10000;i++){
    const r=1+rnd(12),m=Array.from({length:r},()=>1+rnd(8)),T=prod(m.map(x=>x+1)),U=prod(m);
    ck(T-U>=r&&2*T-r-U>=T,"charged signed count");counts.inheritedChargeCountControls++;
  }
  // Exact known FiveSupport balances, all outside H2 (e<41).
  function factorBig(n){let a=[];for(let q=2n;q*q<=n;q+=(q===2n?1n:2n))while(n%q===0n){a.push(q);n/=q}if(n>1n)a.push(n);return a}
  function forest(beta,n,seen){
    const Q=pow(beta,n)+1n,gamma=7-beta,roots=[];
    let direct=0;
    for(const p of factorBig(Q)){
      if(p===BigInt(gamma)){direct++;continue}
      ck(p!==2n&&p!==5n,"ordinary root");
      const rows=[];
      function add(q){ck(!seen.has(q.toString())&&q!==2n&&q!==5n,"unique supply");seen.add(q.toString());let y=q+1n,h=0,w=0;
        while(y%2n===0n){h++;y/=2n}while(y%5n===0n){w++;y/=5n}rows.push({p:q,h,w});for(const r of factorBig(y))add(r)}
      add(p);roots.push({p,rows});
    }
    return {Q,roots,direct};
  }
  for(const [a,e] of [[2,1],[6,1],[18,4]]){
    const seen=new Set(),B=forest(2,a,seen),F=forest(5,e,seen),X=B.direct+sum(B.roots.flatMap(x=>x.rows.map(r=>r.w))),Y=sum(F.roots.flatMap(x=>x.rows.map(r=>r.h)));
    ck(e===X+sum(F.roots.flatMap(x=>x.rows.map(r=>r.w)))&&a===Y+sum(B.roots.flatMap(x=>x.rows.map(r=>r.h))),"known exact transfer");
    ck(pow(2,Y)<pow(5,X)&&pow(5,X)<pow(2,Y+1),"known transfer floor");
    function actualGroups(beta,n,G){
      let u=n,b=1;while(u%2===0){u/=2;b*=2}
      const ps=f(u).map(x=>x[0]),choices=ps.length?[[],[ps[ps.length-1]],ps]:[[]];
      const out=[];
      for(const S of choices){
        const gs=groups(beta,b,u,S),vectors=[];
        for(const x of gs){
          const rows=G.roots.filter(r=>x.Q%r.p===0n).flatMap(r=>r.rows);
          let Q=x.Q,direct=0;while(Q%BigInt(7-beta)===0n){direct++;Q/=BigInt(7-beta)}
          const H=sum(rows.map(r=>r.h))+(beta===5?direct:0),W=sum(rows.map(r=>r.w))+(beta===2?direct:0);
          let A=1n,C=1n;for(const r of rows){A*=r.p+1n;C*=r.p}
          ck(x.Q*A===pow(2,H)*pow(5,W)*C,"exact packet cancellation");
          vectors.push(beta===2?{x:W,y:x.D-H}:{z:x.D-W,h:H});
        }
        out.push(vectors);counts.actualPacketPartitions++;
      }
      return out;
    }
    const bs=actualGroups(2,a,B),fs=actualGroups(5,e,F);
    for(const v of bs)for(const w of fs){coupled(X,Y,v,w);counts.actualCoupledControls++}
    counts.knownExactBalances++;
  }
  for(let r=16;r<=200;r++)for(let t=Math.ceil(r/2);t<=2*r;t++){
    let k=1;while(pow(r+1,k)<pow(2,t))k++;
    let l=1;while(pow(t+1,l)<pow(2,r))l++;
    if(2*k<=r&&2*l<=t){
      ck(pow(r+1,k)>=pow(2,t)&&pow(t+1,l)>=pow(2,r),"derived subset scale");
      ck(pow(r+1,k-1)<pow(2,t)&&pow(t+1,l-1)<pow(2,r),"minimality");
      counts.nearProductScaleControls++;
    }
  }
  return {status:"PASS",counts,scope:"Exact integer checks of grouping identities, determinant arithmetic, negative-budget capacities, and three known FiveSupport controls outside original H2. Abstract vectors are not actual solutions; finite tests do not prove the universal result."};
}
console.log(JSON.stringify(audit(),null,2));
