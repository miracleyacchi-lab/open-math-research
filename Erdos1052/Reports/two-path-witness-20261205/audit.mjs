function audit() {
  const counts={targetCuts:0,prefixSubsets:0,startCases:0,boundedStates:0,trialEdges:0,primeEdges:0,crossings:0,exitBounds:0,primeTests:0,endpointChecks:0,sampledPathChecks:0,highLeafTailChecks:0,sourceControls:0};
  const abs=x=>x<0n?-x:x, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x};
  const Q=(u,v=1n)=>{u=BigInt(u);v=BigInt(v);if(v===0n)throw Error("zero denominator");if(v<0n){u=-u;v=-v}let d=gcd(u,v);return [u/d,v/d]};
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],min=(a,b)=>cmp(a,b)<=0n?a:b,aq=a=>Q(abs(a[0]),a[1]),str=a=>a[1]===1n?String(a[0]):a[0]+"/"+a[1];
  const ck=(x,m)=>{if(!x)throw Error(m)},pow=(b,e)=>BigInt(b)**BigInt(e);
  const primeCache=new Map();
  function prime(p){
    if(p<2n)return false;
    if(primeCache.has(p))return primeCache.get(p);
    counts.primeTests++;
    // Regression only: all accepted/rejected primality tests are exact trial division.
    // This guard is not a hypothesis of the general finite-state theorem.
    if(p>1000000000n)throw Error("regression trial-division guard");
    let ok=true;
    if(p%2n===0n)ok=p===2n;
    else for(let d=3n;d*d<=p;d+=2n)if(p%d===0n){ok=false;break}
    primeCache.set(p,ok);return ok;
  }
  const ordinary=p=>p!==2n&&p!==5n&&prime(p);
  function start(T,p,c,B,stats){
    counts.startCases++;
    const [U,V]=T;let z=U*p-V*c;
    ck(z!==0n,"initial equality");
    if(z<0n)return Q(-z,V*p);
    if(z>U)return Q(z-U,V*(p-1n));
    let stack=[[p,z]],delta=null;
    while(stack.length){
      [p,z]=stack.pop();counts.boundedStates++;stats.states++;if(p>stats.maxPrime)stats.maxPrime=p;
      ck(1n<=z&&z<=U,"bounded state");
      if(stats.states>1000000)throw Error("regression state guard");
      let m0=2n*U/z+1n;if(m0<2n)m0=2n;
      let d=Q(z,V*p),exit=Q(m0*z-2n*U,V*(m0*p-2n));
      ck(exit[0]>0n,"positive exit gap");
      delta=delta===null?min(d,exit):min(delta,min(d,exit));counts.exitBounds++;
      // Compare exit bound to several larger multipliers without primality.
      for(let k=0n;k<6n;k++){
        let m=m0+k,d1=Q(m*z-2n*U,V*(m*p-2n));ck(cmp(d1,exit)>=0n,"monotone exit");counts.endpointChecks++;
      }
      for(let m=2n;m<=2n*U/z;m++){
        let q=m*p-1n,z1=m*z-U;counts.trialEdges++;stats.edges++;
        if(q<=B||!ordinary(q))continue;
        counts.primeEdges++;ck(q>p,"strict prime growth");ck(z1!==0n,"equality at new prime");
        if(z1<0n){delta=min(delta,Q(-z1,V*q));counts.crossings++}
        else stack.push([q,z1]);
      }
    }
    return delta;
  }
  function subsets(ps){let s=[[]];for(let p of ps)s=s.concat(s.map(a=>a.concat(p)));return s}
  function prodF(A){let f=Q(1);for(let p of A)f=mul(f,Q(p+1n,p));return f}
  function gap(R,B){
    let ps=[];for(let p=3n;p<=B;p++)if(ordinary(p))ps.push(p);
    let stats={states:0,maxPrime:0n,edges:0,prefixes:0},delta=null;
    for(let A of subsets(ps)){
      let f=prodF(A),d;counts.prefixSubsets++;stats.prefixes++;
      ck(cmp(f,R)!==0n,"finite prefix equality");
      if(cmp(f,R)>0n)d=sub(f,R);
      else{
        let T=div(R,f),eps=sub(T,Q(1));
        d=min(sub(R,f),mul(f,div(eps,Q(2))));
        for(let p of A)d=min(d,mul(f,start(T,p,p,B,stats)));
        let cap=add(Q(1),div(Q(4),eps)),P=cap[0]/cap[1];
        for(let p=B+1n>3n?B+1n:3n;p<=P;p++)if(ordinary(p))d=min(d,mul(f,start(T,p,p+1n,B,stats)));
      }
      ck(d[0]>0n,"positive gap");
      delta=delta===null?d:min(delta,d);
    }
    let b=1;while(pow(2,b)<B||cmp(Q(2*(4*b+5),pow(2,b)),div(delta,Q(4)))>0n)b++;
    counts.targetCuts++;
    return {delta,stats,L:pow(2,b),b};
  }
  const targets=[Q(5,4),Q(25,16),Q(8,5),Q(32,25),Q(125,64),Q(128,125),Q(2),Q(5,3),Q(25,13),Q(125,63)];
  let rows=[],certs=[];
  for(let R of targets)for(let B of [0n,7n]){
    let z=gap(R,B);certs.push({R,B,...z});
    rows.push({target:str(R),B:Number(B),delta:str(z.delta),L:String(z.L),states:z.stats.states,maxStatePrime:String(z.stats.maxPrime),prefixes:z.stats.prefixes,trialEdges:z.stats.edges});
  }
  // Independent direct products of randomly sampled genuine short prime paths.
  let seed=105220261205n;
  const rand=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  let seeds=[];for(let p=3n;p<=151n;p++)if(ordinary(p))seeds.push(p);
  for(let it=0;it<2500;it++){
    let cert=certs[rand(certs.length)],{R,B,delta}=cert;
    let low=[];for(let p of seeds)if(p<=B&&rand(2))low.push(p);
    let P,tail=[],f=prodF(low);
    if(low.length&&rand(2)){
      P=low[rand(low.length)];
    }else{
      let opts=seeds.filter(p=>p>B);P=opts[rand(opts.length)];tail.push(P);f=mul(f,Q(P+1n,P));
    }
    ck(cmp(aq(sub(f,R)),delta)>=0n,"initial direct-product gap");counts.sampledPathChecks++;
    for(let j=0;j<4;j++){
      let m=2n+BigInt(rand(18)),q=m*P-1n;
      if(q<=B||!ordinary(q))continue;
      tail.push(q);P=q;f=mul(f,Q(q+1n,q));
      ck(cmp(aq(sub(f,R)),delta)>=0n,"direct-product gap");counts.sampledPathChecks++;
    }
  }
  // Independent partial sums of the high-leaf envelope (all smooth pairs,
  // not just primes). All comparisons are exact integer cross products.
  for(let b=1;b<=42;b++){
    let L=pow(2,b),H=b+12,W=b+8,D=pow(2,H)*pow(5,W),s=0n;
    for(let h=1;h<=H;h++)for(let w=0;w<=W;w++){let t=pow(2,h)*pow(5,w);if(t>L)s+=2n*(D/t)}
    ck(s*L<BigInt(4*b+5)*D,"uniform high-leaf bound");counts.highLeafTailChecks++;
  }
  // Exact full source controls for known E (not original H2): path partition
  // using one child per internal row, compare its leaf path product.
  function fac(x){let a=[];for(let d=2n;d*d<=x;d+=(d===2n?1n:2n))while(x%d===0n){a.push(d);x/=d}if(x>1n)a.push(x);return a}
  for(const [a,e] of [[2,1],[6,1],[18,4]]){
    let seen=new Set(),p=[],ch=[],roots=[];
    function add(v){ck(v!==2n&&v!==5n&&!seen.has(String(v)),"known supply");seen.add(String(v));let i=p.length;p.push(v);ch.push([]);let z=v+1n;while(z%2n===0n)z/=2n;while(z%5n===0n)z/=5n;for(let q of fac(z))ch[i].push(add(q));return i}
    for(let [base,n,other] of [[2,a,5],[5,e,2]]){let z=pow(base,n)+1n;while(z%BigInt(other)===0n)z/=BigInt(other);for(let q of fac(z))roots.push(add(q))}
    let selected=new Set(ch.filter(c=>c.length).map(c=>c[0])),paths=[];
    for(let i=0;i<p.length;i++)if(!selected.has(i)){let path=[];for(let j=i;j!==undefined;j=ch[j][0])path.push(p[j]);paths.push(path.reverse())}
    let full=prodF(p),expected=div(Q(2),mul(Q(pow(2,a)+1n,pow(2,a)),Q(pow(5,e)+1n,pow(5,e))));
    ck(cmp(full,expected)===0n,"known E abundance");
    for(let path of paths){let l=path[0];ck(cmp(prodF(path),Q(l+1n,l-1n))<=0n,"known path bound");counts.sourceControls++}
  }
  return {status:"PASS",counts,rows,scope:"Exact rational finite-state gap certificates for the listed rational targets and cutoffs only. Trial division is exact; sampled prime paths and known small balances are not H2 witnesses. General termination and bounds are mathematical proofs."};
}
console.log(JSON.stringify(audit(),null,2));
