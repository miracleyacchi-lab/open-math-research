function audit(rows) {
  const abs=x=>x<0n?-x:x,gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x};
  const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
  const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],min=(a,b)=>cmp(a,b)<=0n?a:b,prod=a=>a.reduce(mul,Q(1)),sum=a=>a.reduce(add,Q(0)),str=a=>a[1]===1n?String(a[0]):`${a[0]}/${a[1]}`;
  const parse=s=>Q(...String(s).split("/").map(BigInt)),pow=(b,k)=>BigInt(b)**BigInt(k),ell=n=>n.toString(2).length-1,ck=(x,m)=>{if(!x)throw Error(m)};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  let seed=1052202612051451n;const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
  let c={tailFormula:0,primeCorrections:0,primeTests:0,tableRows:0,tailComparisons:0,thresholdChecks:0,localTrees:0,forestSamples:0,frontierChecks:0,uniqueFrontierChains:0,antichainPairs:0,actualCloseExamples:0,exactEndpointModels:0,positivePolynomialChecks:0,properDenominatorChecks:0,finitePairBounds:0,extensionTelescopes:0,exactGapSteps:0,shiftedDigitChecks:0,knownBalanceControls:0};
  const cache=new Map();
  function prime(p){
    if(cache.has(String(p)))return cache.get(String(p));c.primeTests++;
    if(p>100000000n)throw Error("regression prime guard");
    let z=p>=2n;
    if(z&&p!==2n&&p%2n===0n)z=false;
    if(z)for(let d=3n;d*d<=p;d+=2n)if(p%d===0n){z=false;break}
    cache.set(String(p),z);return z;
  }
  const ordinary=p=>p!==2n&&p!==5n&&prime(p);
  // Exact infinite majorant sum_{h>=1,w>=0} min(2/M,4/(2^h*5^w)).
  function U(M){
    let v=Q(0),w=0,t=1n;
    while(t<=2n*M){
      let H=ell(2n*M/t);
      v=add(v,Q(2n*BigInt(H),M));
      v=add(v,Q(4,pow(2,H)*t));
      t*=5n;w++;
    }
    v=add(v,Q(5,t));c.tailFormula++;
    return v;
  }
  // Replace only explicitly inspected smooth pairs by their exact leaf bounds,
  // or zero for labels that are not ordinary primes. Outside C use the old majorant.
  function corrected(M,C){
    let v=U(M),included=0;
    for(let t=1n;2n*t<=C;t*=5n)for(let s=2n*t;s<=C;s*=2n){
      let old=min(Q(2,M),Q(4,s)),p=s-1n;
      if(ordinary(p)){v=add(v,sub(min(Q(2,M),Q(2,p-1n)),old));included++}
      else v=sub(v,old);
      c.primeCorrections++;
    }
    return {v,included};
  }
  const table=[];
  for(let row of rows){
    const d=parse(row.delta),B=BigInt(row.B),R=parse(row.target);let b=1,M=2n;
    while(M<B||cmp(mul(Q(2),U(M)),mul(Q(2,3),d))>0n){M*=2n;b++}
    // delta/4 plus 2U <= 11delta/12.
    const uv=U(M);
    ck(cmp(add(div(d,Q(4)),mul(Q(2),uv)),d)<0n,"strict gap");
    if(M>2n&&M/2n>=B)ck(cmp(mul(Q(2),U(M/2n)),mul(Q(2,3),d))>0n,"minimal dyadic majorant");
    table.push({target:row.target,B:row.B,delta:row.delta,M:String(M),U:str(uv),b});c.tableRows++;
  }
  // Check exact infinite sum against finite rectangle plus exact outside rectangle
  // whenever every omitted term is in the geometric regime.
  for(let it=0;it<120;it++){
    let M=2n+BigInt(rnd(20000)),H=ell(2n*M)+3,W=1;
    while(pow(5,W)<=2n*M)W++;
    W+=2;
    let v=Q(0);
    for(let h=1;h<=H;h++)for(let w=0;w<=W;w++)v=add(v,min(Q(2,M),Q(4,pow(2,h)*pow(5,w))));
    // h>H, 0<=w<=W, and w>W, all h>=1.
    const a=mul(Q(4,pow(2,H)),mul(Q(5,4),sub(Q(1),Q(1,pow(5,W+1)))));
    const b=Q(1,pow(5,W));
    ck(cmp(add(add(v,a),b),U(M))===0n,"independent rectangular sum");c.tailComparisons++;
  }
  const M=2048n,B=7n,d=Q(2,49),ref=corrected(M,64n*M),err=mul(Q(2),add(Q(1,pow(2,8)),Q(1,pow(5,41))));
  ck(cmp(err,div(d,Q(4)))<0n&&cmp(add(err,mul(Q(2),ref.v)),d)<0n,"refined H2 example");c.thresholdChecks++;
  const frontier=[];
  for(let p=B+1n;p<=M;p++)if(ordinary(p)){
    let t=p+1n;while(t%2n===0n)t/=2n;while(t%5n===0n)t/=5n;
    if([1n,3n,7n,21n].includes(t))frontier.push({p,mask:t===1n?0:t===3n?1:t===7n?2:3});
  }
  let pairs=0;
  for(let i=0;i<frontier.length;i++)for(let j=i+1;j<frontier.length;j++)if((frontier[i].mask&frontier[j].mask)===0)pairs++;
  function factor(n){let a=[];for(let t=2n;t*t<=n;t+=t===2n?1n:2n)while(n%t===0n){a.push(t);n/=t}if(n>1n)a.push(n);return a}
  function closure(p){
    let seen=new Map(),ok=true;
    function visit(v){
      if(v===2n||v===5n||seen.has(String(v))){ok=false;return}
      let x=v+1n,h=0,w=0;while(x%2n===0n){x/=2n;h++}while(x%5n===0n){x/=5n;w++}
      const ch=factor(x);seen.set(String(v),{p:v,ch,h,w});for(let q of ch)visit(q);
    }visit(p);
    return ok?seen:null;
  }
  function fset(a){return prod([...a.values()].map(x=>Q(x.p+1n,x.p)))}
  const pool=[];
  for(let p=3n;p<=6000n;p++)if(ordinary(p)){const a=closure(p);if(a&&cmp(fset(a),Q(2))<0n){pool.push(a);c.localTrees++}}
  function testForest(S,B,M){
    let P=[...S.values()].filter(x=>x.p<=M),high=P.filter(x=>x.p>B),a=high.filter(x=>x.ch.every(q=>q<=B));
    // By descent every high vertex has a high-minimal descendant.
    const parent=new Map();for(let x of P)for(let q of x.ch){ck(!parent.has(String(q)),"unique parent");parent.set(String(q),x.p)}
    let ancestors=new Map();
    for(let x of a){
      const v=new Set([String(x.p)]);let p=x.p;
      while(parent.has(String(p))){p=parent.get(String(p));v.add(String(p))}
      ancestors.set(String(x.p),v);
    }
    for(let x of high)ck(a.some(y=>ancestors.get(String(y.p)).has(String(x.p))),"frontier coverage");
    for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
      ck(!ancestors.get(String(a[i].p)).has(String(a[j].p))&&!ancestors.get(String(a[j].p)).has(String(a[i].p)),"incomparable");
      let A=closure(a[i].p),B=closure(a[j].p);ck(A&&B&&[...A.keys()].every(k=>!B.has(k)),"disjoint complete descendants");c.antichainPairs++;
    }
    if(a.length<=1){
      high.sort((x,y)=>x.p<y.p?-1:1);
      for(let i=1;i<high.length;i++)ck(high[i].ch.includes(high[i-1].p),"unique crossing gives one path");
      c.uniqueFrontierChains++;
    }
    let all=fset(S),low=prod(P.map(x=>Q(x.p+1n,x.p)));
    ck(cmp(sub(all,low),mul(Q(2),U(M)))<=0n,"uniform forest product tail");
    c.frontierChecks++;
    return a.map(x=>x.p);
  }
  for(let it=0;it<700;it++){
    let S=new Map();
    for(let j=0;j<1+rnd(6);j++){
      let a=pool[rnd(pool.length)],ok=[...a.keys()].every(k=>!S.has(k));if(!ok)continue;
      let z=new Map([...S,...a]);if(cmp(fset(z),Q(2))<0n)S=z;
    }
    for(let B of [0n,3n,7n,31n,127n,511n]){
      let M=pow(2,ell(B+2n)+1+rnd(3));testForest(S,B,M);
    }c.forestSamples++;
  }
  const known=[];
  for(let [a,e] of [[2,1],[6,1],[18,4]]){
    let S=new Map();
    for(let [beta,n,other] of [[2,a,5],[5,e,2]]){
      let x=pow(beta,n)+1n;while(x%BigInt(other)===0n)x/=BigInt(other);
      for(let p of factor(x)){
        let C=closure(p);ck(C&&[...C.keys()].every(k=>!S.has(k)),"known exact ordinary supply");for(let [k,v] of C)S.set(k,v);
      }
    }
    let f=fset(S);ck(cmp(f,div(Q(2),mul(Q(pow(2,a)+1n,pow(2,a)),Q(pow(5,e)+1n,pow(5,e)))))===0n,"known E");
    let aB=testForest(S,7n,2048n);
    if(cmp(absQ(sub(f,Q(2))),div(d,Q(4)))<=0n){ck(aB.length>=2,"actual close control");c.actualCloseExamples++}
    known.push({a,e,frontier:aB.map(String)});c.knownBalanceControls++;
  }
  function absQ(a){return Q(abs(a[0]),a[1])}
  // Exact finite source-normalization controls. These are NOT claimed to form
  // a nested H2 family. Some integer root groups contain composite labels.
  for(let it=0;it<600;it++){
    let n=6+rnd(25),fac=factor(pow(2,n)+1n),r=Math.min(4,fac.length);if(r<2)continue;
    let pp=Array(r).fill(1n);
    for(let i=0;i<fac.length;i++)pp[i%r]*=fac[i];
    let H=Array(r).fill(1);for(let i=r;i<n;i++)H[rnd(r)]++;
    let x=pp.map((p,i)=>Q(p,pow(2,H[i]))),P=prod(x),L=Q(1);
    ck(cmp(P,add(L,Q(1,pow(2,n))))===0n,"exact model source");
    let u=Q(1,BigInt(r)*(pow(2,n)+1n)),a=x.slice(0,r-1).map(t=>mul(t,sub(Q(1),u)));a.push(div(L,prod(a)));
    ck(a.every((v,i)=>cmp(v,x[i])<0n)&&cmp(prod(a),L)===0n,"strict rational normalized target model");
    let v=Q(0),v0=Q(0),D=1n,Dc=1n,hmin=Math.min(...H),nH=sumInt(H);
    function sumInt(a){return a.reduce((s,x)=>s+x,0)}
    for(let mask=0;mask<(1<<r)-1;mask++){
      let w=Q(1+rnd(5),1+rnd(7)),S=x.filter((_,i)=>(mask>>i)&1),S0=a.filter((_,i)=>(mask>>i)&1);
      v=add(v,mul(w,prod(S)));v0=add(v0,mul(w,prod(S0)));Dc=lcm(Dc,w[1]);
      if(mask)ck(cmp(prod(S),mul(prod(S0),add(Q(1),Q(1,pow(2,n)))))<=0n,"proper subset relative bound");
    }
    D=lcm(Dc,v0[1]);let den=D*pow(2,nH-hmin),diff=sub(v,v0);
    ck(diff[0]>0n&&den%diff[1]===0n&&cmp(diff,Q(1,den))>=0n,"proper polynomial denominator");
    ck(cmp(diff,mul(v0,Q(1,pow(2,n))))<=0n&&cmp(Q(pow(2,hmin)),mul(Q(D),v0))<=0n,"rational positive polynomial bound");
    c.exactEndpointModels++;c.positivePolynomialChecks++;c.properDenominatorChecks++;
    // Same denominator argument with a later rational endpoint target, rather
    // than a fixed limit. The constructed alpha vector is a rational model.
    ck(cmp(Q(v0[1]),div(Q(pow(2,hmin)),mul(Q(Dc),v0)))>=0n,"finite pair denominator");c.finitePairBounds++;
  }
  // Verify the scaled increment identity on arbitrary finite pure-height words.
  // These are relaxed odd-integer words; exact source equality is not asserted.
  for(let it=0;it<1600;it++){
    let r=2+rnd(5),a0=1+rnd(9),p=[],H=[],J=[],x=[],y=[],s=[],a;
    for(let i=0;i<r;i++){
      let z=3n+2n*BigInt(rnd(100)),h=0;
      for(let j=0;j<1+rnd(6);j++){let w=1+rnd(8);z=pow(2,w)*z-1n;h+=w}
      p.push(z);H.push(h);
    }
    a=a0+H.reduce((v,w)=>v+w,0);
    for(let i=0;i<r;i++){
      let z=p[i],h=H[i],d=[],S=Q(0);
      for(let j=0;j<rnd(5);j++){let w=1+rnd(10);z=pow(2,w)*z-1n;h+=w;d.push(h-a);S=add(S,h>=a?Q(1,pow(2,h-a)):Q(pow(2,a-h)))}
      ck(d.every((v,k)=>k===0||v>d[k-1]),"distinct shifted digits");c.shiftedDigitChecks++;
      x.push(Q(p[i],pow(2,H[i])));y.push(Q(z,pow(2,h)));J.push(h);
      s.push(S);ck(cmp(S,mul(Q(pow(2,a)),sub(x[i],y[i])))===0n,"scaled block digits");
    }
    let lhs=mul(Q(pow(2,a)),sub(prod(x),prod(y))),rhs=Q(0);
    for(let i=0;i<r;i++)rhs=add(rhs,mul(s[i],prod([...y.slice(0,i),...x.slice(i+1)])));
    ck(cmp(lhs,rhs)===0n,"multiray exact telescope");c.extensionTelescopes++;
  }
  return {status:"PASS",counts:c,table,refinedExample:{R:"2",B:7,M:2048,inspectionLimit:131072,upperTail:str(ref.v),includedSmoothPrimePairs:ref.included,candidateVertices:frontier.length,compatiblePairs:pairs,known},scope:"Exact integer/rational regressions only. Local prime trees and three known E examples are not original H2 witnesses; synthetic endpoint/word profiles are not asserted to be actual nested solutions. General frontier and nested-ray statements have separate symbolic proofs."}
}
import { readFileSync } from 'node:fs';
const rows=JSON.parse(readFileSync(new URL('../two-path-witness-20261205/verification.json',import.meta.url),'utf8')).rows;
console.log(JSON.stringify(audit(rows),null,2));
