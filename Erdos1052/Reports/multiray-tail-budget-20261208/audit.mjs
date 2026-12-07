function audit() {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const pow=n=>1n<<BigInt(n);
  const abs=n=>n<0n?-n:n;
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const v2=n=>{n=abs(n);if(n===0n)throw Error("zero valuation");let k=0;while(n%2n===0n){n/=2n;k++}return k};
  const prod=xs=>xs.reduce((a,b)=>a*b,1n);
  const factor=n=>{let f=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){let k=0;while(n%p===0n){n/=p;k++}if(k)f.push([p,k])}if(n>1n)f.push([n,1]);return f};
  let seed=1207n;const rand=n=>{seed=(1664525n*seed+1013904223n)%pow(32);return Number(seed%BigInt(n))};
  const checks={syntheticSourceProfiles:0,affinePaths:0,cofactorCongruenceTriggers:0,gcdChecks:0,eliminatedIdentity:0,protectedPrefixCongruences:0,smallConstantGapControls:0,zeroConstantExamples:0,actualBalances:0,actualCutStates:0,actualMultiRayCuts:0,actualMultiRayReturns:0,boundRecurrences:0};
  function word(A,hs){
    let p=A,H=0,D=0n;for(let h of hs){p=pow(h)*p-1n;D=pow(h)*D+1n;H+=h}let T=H-hs[0];
    assert(p===pow(H)*A-D,"affine");assert(pow(T)<=D&&D<pow(T+1),"tail intercept");
    checks.affinePaths++;return {A,H,D,T,p,first:pow(hs[0])*A-1n};
  }
  function profile(b,C,rs){
    let N=pow(b)+1n,r=rs.length,J=rs.reduce((t,w)=>t+w.T+1,0);
    assert(C*prod(rs.map(w=>w.A))===N,"old source");
    rs.sort((a,b)=>a.H-b.H);let w=rs[0],M=w.H,U=pow(M),B=prod(rs.slice(1).map(w=>w.A)),D=prod(rs.map(w=>w.D)),Dm=D/w.D,G=U-C*B*w.D;
    let a=b+rs.reduce((t,w)=>t+w.H,0),res=C*prod(rs.map(w=>w.p))-pow(a)-1n;
    let Hminus=a-b-M,P=prod(rs.slice(1).map(w=>w.p));
    assert((U*pow(b)+G)*P-B*(U*pow(b+Hminus)+1n)===B*res,"eliminated endpoint");
    checks.eliminatedIdentity++;
    let s=r%2===0?1n:-1n,E=(r%2===0?-1n:1n)*Dm*G-B;
    assert((B*res-E)%pow(Math.min(b,rs[1].H))===0n,"constant gap congruence");
    checks.smallConstantGapControls++;
    let S=0;
    for(let k=0;k<r;k++){
      let left=C*prod(rs.slice(0,k).map(w=>w.p))*prod(rs.slice(k).map(w=>w.D))*( (r-k)%2===0?1n:-1n)-1n;
      assert((res-left)%pow(rs[k].H)===0n,"prefix congruence"); checks.protectedPrefixCongruences++;
      if(k>0 && res===0n)assert(rs[k].H<=b+S+J,"height recurrence");
      S+=rs[k].H;
    }
    if(D>1n&&rs.every(w=>w.first>pow(b))&&(C===1n||((C-1n)&(C-2n))===0n)&&((C*D-s)%U===0n)){
      checks.cofactorCongruenceTriggers++;
      if(C>1n){let g=(C-1n).toString(2).length-1;assert(g<=J,"g bound")}
      assert(M<=2*J&&C*B<U,"min height/cofactor bound");
      if(E!==0n&&G>0n)assert(abs(E)<pow(3*J+1),"bounded residue");
      if(res===0n){
        assert(G>0n,"positive residual");if(E!==0n)assert(b<=5*J,"old exponent");
        else assert(r%2===1&&Dm===B&&G===1n,"intermediate return");
      }
    }
    checks.syntheticSourceProfiles++;
  }
  for(let a=2;a<=30;a++)for(let b=2;b<=30;b++){
    let g=Number(gcd(BigInt(a),BigInt(b))),C=(a/g)%2&&(b/g)%2?pow(g)+1n:1n;
    assert(gcd(pow(a)+1n,pow(b)+1n)===C,"plus gcd");checks.gcdChecks++;
  }
  for(let b=2;b<=27;b++){
    let N=pow(b)+1n,fs=factor(N);
    for(let [p,k] of fs)if(k>1){fs=[];break}
    let q=fs.map(x=>x[0]).filter(p=>p!==5n);
    if(q.length<2)continue;
    for(let trial=0;trial<80;trial++){
      let chosen=q.filter(()=>rand(2)===1);if(chosen.length<2)chosen=q.slice(0,2);
      let C=N/prod(chosen);
      let rs=chosen.map(A=>{let h=1;while(pow(h)*A-1n<=pow(b))h++;h+=rand(4);
        let hs=[h];for(let j=0,n=rand(5);j<n;j++)hs.push(1+rand(5));
        return word(A,hs)});
      profile(b,C,rs);
    }
  }
  // Explicit purely arithmetic E=0 constant profiles; old bottom product A1
  // and new labels are not asserted prime or admissible.
  let d=18,C=5n*109n,B=13n*37n,base=pow(d)+1n;
  for(let t of [3,5,7,9]){
    let b=d*t,A1=(pow(b)+1n)/base;
    let w1=word(A1,[d+1,...Array(d-1).fill(1)]);
    function wordWithD(A,D,H){
      let exps=[];for(let j=0,n=D;n>0n;j++,n>>=1n)if(n&1n)exps.push(j);
      exps.reverse();let T=exps[0],hs=[H-T];
      for(let j=0;j+1<exps.length;j++)hs.push(exps[j]-exps[j+1]);
      let w=word(A,hs);assert(w.D===D,"specified intercept");return w;
    }
    let w2=wordWithD(13n,37n,b+12),w3=wordWithD(37n,13n,b+14);
    let U=pow(w1.H),G=U-C*B*w1.D;
    assert(G===1n&&w2.D*w3.D===B&&C*B*w1.p===pow(b+w1.H)+1n,"zero-constant profile");
    profile(b,C,[w1,w2,w3]);checks.zeroConstantExamples++;
  }
  // Genuine full balances and all choices of top pure unary prefixes.
  let actual=[];
  function forest(base,a){
    let rows=new Map(),roots=[];
    function visit(p){
      assert(!rows.has(String(p)),"ordinary supply collision");
      let fs=factor(p+1n),h=fs.find(x=>x[0]===2n)?.[1]??0,w=fs.find(x=>x[0]===5n)?.[1]??0;
      let ch=fs.filter(x=>x[0]!==2n&&x[0]!==5n);assert(ch.every(x=>x[1]===1),"row square");
      rows.set(String(p),{h,w,ch:ch.map(x=>x[0])});ch.forEach(x=>visit(x[0]));
    }
    for(let [p,k] of factor(base**BigInt(a)+1n))if(p!==2n&&p!==5n){assert(k===1,"source square");roots.push(p);visit(p)}
    return {roots,rows};
  }
  for(let [a,e] of [[2,1],[6,1],[18,4]]){
    let f2=forest(2n,a),f5=forest(5n,e),P=[...f2.rows.keys(),...f5.rows.keys()];
    assert(new Set(P).size===P.length,"source overlap");
    let lhs=(pow(a)+1n)*(5n**BigInt(e)+1n)*prod(P.map(s=>BigInt(s)+1n));
    let rhs=pow(a+1)*5n**BigInt(e)*prod(P.map(BigInt));
    assert(lhs===rhs,"actual E");checks.actualBalances++;
    let choices=f2.roots.map(p=>{
      let opts=[{root:p,H:0}],H=0,q=p;
      for(;;){let w=f2.rows.get(String(q));if(w.w!==0||w.ch.length!==1)break;H+=w.h;q=w.ch[0];opts.push({root:q,H})}return opts
    });
    let c=factor(pow(a)+1n).find(x=>x[0]===5n)?.[1]??0,details=[];
    function walk(k,v){
      if(k<choices.length){for(let o of choices[k])walk(k+1,[...v,o]);return}
      let b=a-v.reduce((s,x)=>s+x.H,0),delta=5n**BigInt(c)*prod(v.map(x=>x.root))-pow(b);
      assert(delta>0n&&b>=1,"actual positive cut");checks.actualCutStates++;
      let r=v.filter(x=>x.H>0).length;if(r>=2){checks.actualMultiRayCuts++;details.push({b,r,delta:String(delta)});if(delta===1n)checks.actualMultiRayReturns++}
    }
    walk(0,[]);actual.push({a,e,binaryRoots:f2.roots.map(String),multiRayCuts:details});
  }
  for(let J=2;J<=50;J++)for(let r=2;r<=J;r++){
    let b=5n*BigInt(J),S=2n*BigInt(J);for(let k=1;k<r;k++)S=2n*S+b+BigInt(J);
    assert(b+S===(pow(r+2)-1n)*BigInt(J),"closed height recurrence");checks.boundRecurrences++;
  }
  return {checks,actual,scope:"Synthetic source profiles and zero-constant examples do not assert primality, complete supply, or exact E at both endpoints. All three genuine E controls are outside H2. No actual multi-ray exact return was found. Arithmetic regressions, not proofs."};
}
console.log(JSON.stringify(audit(),null,2));
