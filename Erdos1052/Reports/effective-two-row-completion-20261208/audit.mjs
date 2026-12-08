// Exact BigInt regression for effective two-row completion; finite tests are not proof.
function audit(){
 const abs=n=>n<0n?-n:n,prod=a=>a.reduce((s,v)=>s*v,1n),norm=a=>a.reduce((s,v)=>s+abs(v),0n);
 const trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a.length?a:[0n]};
 const zero=a=>a.length===1&&a[0]===0n,deg=a=>zero(a)?-1:a.length-1;
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(c=>c*k)),sub=(a,b)=>add(a,sc(b,-1n));
 const mul=(a,b)=>{let z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const pp=a=>a.reduce(mul,[1n]),val=(a,x)=>a.reduceRight((s,c)=>s*x+c,0n),eq=(a,b)=>zero(sub(a,b)),max=(...a)=>a.reduce((u,v)=>u>v?u:v);
 const assert=(c,m)=>{if(!c)throw Error(m)};
 let seed=10521208;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const counts={syntheticForests:0,genuineCuts:0,comparablePairs:0,incomparableControls:0,oneUnknown:0,zeroUnknown:0,reconstructionIdentities:0,coefficientNormChecks:0,pseudoDivisionChecks:0,largeArgumentChecks:0,exactPolynomialQuotients:0,nonzeroRemainders:0,defectHeightChecks:0};
 function pseudorem(A,B){
  assert(!zero(B),"zero denominator");let R=A.slice(),q=0;
  const b=B.at(-1),n=Math.max(deg(A),deg(B),0),H=max(2n,norm(A),norm(B));
  while(!zero(R)&&deg(R)>=deg(B)){
   const sh=deg(R)-deg(B),lc=R.at(-1);
   R=sub(sc(R,b),Array(sh).fill(0n).concat(sc(B,lc)));q++;
   assert(q<=n+1,"pseudo steps");
  }
  assert(norm(R)<=(2n*H)**BigInt(n+2),"pseudo norm");
  counts.pseudoDivisionChecks++;return R;
 }
 function fixture(beta,g,par,pol,den,m,C,kind){
  const r=par.length,x=beta**BigInt(g),kids=par.map((_,i)=>par.map((j,k)=>j===i?k:-1).filter(k=>k>=0)),roots=par.map((j,i)=>j<0?i:-1).filter(i=>i>=0);
  let f=Array(r);
  for(let i=r-1;i>=0;i--){f[i]=m[i]*prod(kids[i].map(j=>f[j]))-1n;if(f[i]<=0n)return;}
  const p=C*prod(m),q=C*prod(roots.map(i=>f[i]));
  assert(pol.every((G,i)=>val(G,x)===den[i]*m[i]&&m[i]>0n&&m[i]%2n===0n),"known rows");
  if(p%x!==0n||q<=x*x)return;
  const P=[0n,(p-x*x)/x,1n],Q=[q-x*x,0n,1n];
  assert(val(P,x)===p&&val(Q,x)===q,"control polynomials");
  function ancestor(i,j){for(let k=par[j];k>=0;k=par[k])if(k===i)return true;return false}
  function check(E){
   const known=par.map((_,i)=>i).filter(i=>!E.includes(i));
   const D=prod(known.map(i=>den[i])),K=prod(known.map(i=>max(2n,den[i],norm(pol[i])))),G=pp(known.map(i=>pol[i]));
   const S=2n+C+norm(P)+norm(Q),H=2n**BigInt(r)*K*K*S;
   function rootnumer(zs){
    let F=Array(r),DD=Array(r);
    for(let i=r-1;i>=0;i--){
     const ei=E.indexOf(i),N=ei<0?pol[i]:[BigInt(zs[ei])],d=ei<0?den[i]:1n;
     DD[i]=d*prod(kids[i].map(j=>DD[j]));
     F[i]=sub(mul(N,pp(kids[i].map(j=>F[j]))),[DD[i]]);
    }
    assert(prod(roots.map(i=>DD[i]))===D,"root denominator");
    return pp(roots.map(i=>F[i]));
   }
   if(E.length===2){
    const R00=rootnumer([0,0]),A=sub(rootnumer([1,0]),R00),B=sub(rootnumer([0,1]),R00),K1=sub(sub(sub(rootnumer([1,1]),A),B),R00),[i,j]=E;
    assert([R00,A,B,K1].every(F=>norm(F)<=2n**BigInt(r)*K),"root coeff norm");
    counts.coefficientNormChecks+=4;
    assert(val(add(add(sc(K1,m[i]*m[j]),sc(A,m[i])),add(sc(B,m[j]),R00)),x)*C===D*q,"root expansion");
    assert((val(A,x)===0n)===ancestor(j,i)&&(val(B,x)===0n)===ancestor(i,j),"comparability coefficient");
    if(!ancestor(i,j)){counts.incomparableControls++;return;}
    assert(zero(B)&&val(A,x)!==0n,"comparable");
    const N=sub(sub(sc(mul(Q,G),D),sc(mul(K1,P),D)),sc(mul(R00,G),C)),L=sc(mul(A,G),C),V=sc(mul(P,A),D);
    assert(val(L,x)*m[i]===val(N,x)&&val(N,x)*m[j]===val(V,x),"exact recovery");
    assert([N,L,V].every(F=>norm(F)<=H),"recovery norm");
    // Artificial fits need not satisfy deg G <= d. Use the general degree bound.
    assert(deg(N)<=Math.max(deg(P)+deg(G),deg(Q)+deg(G),2*deg(G))&&deg(L)<=2*deg(G)&&deg(V)<=deg(P)+deg(G),"degree");
    pseudorem(N,L);pseudorem(V,N);
    assert(eq(mul(mul(sc(G,C),N),V),sc(mul(mul(P,L),N),D)),"product identity");
    const left=sc(add(add(mul(mul(K1,N),V),mul(mul(A,N),N)),mul(mul(R00,L),N)),C);
    assert(eq(left,sc(mul(mul(Q,L),N),D)),"root rational identity");
    counts.reconstructionIdentities+=2;counts.comparablePairs++;
   }else if(E.length===1){
    const R00=rootnumer([0]),A=sub(rootnumer([1]),R00),N=sc(P,D),L=sc(G,C);
    assert(val(N,x)===m[E[0]]*val(L,x),"one recovery");
    const Z=sub(sub(sc(mul(Q,G),D),sc(mul(A,P),D)),sc(mul(R00,G),C));
    assert(val(Z,x)===0n&&norm(Z)<=H,"one root residual");
    pseudorem(N,L);counts.oneUnknown++;
   }else{
    assert(val(sub(sc(G,C),sc(P,D)),x)===0n&&val(sub(sc(rootnumer([]),C),sc(Q,D)),x)===0n,"zero residual");counts.zeroUnknown++;
   }
   assert(K>=2n**BigInt(known.length)&&norm(G)<=K,"product height");
  }
  check([]);check([rnd(r)]);for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)check([i,j]);
  counts[kind]++;
 }
 for(let t=0;t<125;t++){
  const r=2+rnd(7),beta=t%2?5n:2n,g=1+rnd(4),x=beta**BigInt(g);
  const par=Array.from({length:r},(_,i)=>t%3===0?i-1:i===0||rnd(5)===0?-1:rnd(i));
  const pol=[],den=[],m=[];
  for(let i=0;i<r;i++){const d=BigInt(1+rnd(4)),k=rnd(3),A=Array(k+1).fill(0n);A[k]=2n*d*BigInt(1+rnd(3));A[0]+=2n*d*BigInt(1+rnd(5));if(i===r-1)A[0]+=2n*d*x;pol.push(A);den.push(d);m.push(val(A,x)/d);}
  pol[r-1]=mul(pol[r-1],[0n,1n]);m[r-1]*=x;
  fixture(beta,g,par,pol,den,m,BigInt(1+rnd(5)),"syntheticForests");
 }
 for(const [a,e,list] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
  const ps=list.map(BigInt),srcs=[2n**BigInt(a)+1n,5n**BigInt(e)+1n];
  assert(srcs[0]*srcs[1]*prod(ps.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(ps),"E");
  for(let z=0;z<2;z++){const beta=z?5n:2n,src=srcs[z];let nodes=[],pa=[];
   function visit(p,parent){let i=nodes.length;nodes.push(p);pa.push(parent);for(const q of ps)if((p+1n)%q===0n)visit(q,i);}
   for(const p of ps)if(src%p===0n)visit(p,-1);
   for(let mask=1;mask<(1<<nodes.length);mask++){const I=nodes.map((_,i)=>i).filter(i=>mask>>i&1);if(I.some(i=>pa[i]>=0&&!(mask>>pa[i]&1)))continue;
    const par=I.map(i=>I.indexOf(pa[i])),m=I.map(i=>(nodes[i]+1n)/prod(I.filter(j=>pa[j]===i).map(j=>nodes[j]))),C=src/prod(I.filter((_,j)=>par[j]<0).map(i=>nodes[i]));
    fixture(beta,1,par,m.map(v=>[v]),m.map(()=>1n),m,C,"genuineCuts");
   }
  }
 }
 for(let i=0;i<350;i++){
  let B=trim(Array.from({length:2+rnd(5)},()=>BigInt(rnd(15)-7)));if(deg(B)<1)B=[1n,1n];let A=trim(Array.from({length:1+rnd(7)},()=>BigInt(rnd(15)-7)));if(i%3===0)A=mul(B,A);
  const R=pseudorem(A,B),n=Math.max(deg(A),deg(B),0),H=max(2n,norm(A),norm(B)),x=(2n*H)**BigInt(n+4)+1n;
  assert(val(B,x)!==0n,"large denominator");
  if(!zero(R)){assert(val(A,x)%val(B,x)!==0n,"nonpolynomial large argument");counts.nonzeroRemainders++;}else counts.exactPolynomialQuotients++;
  counts.largeArgumentChecks++;
 }
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return abs(a)};
 for(let i=0;i<500;i++){
  const beta=i%2?5n:2n,g=1+rnd(25),h=rnd(100),k=Math.floor((h+g/2)/g),eps=h-k*g;
  let u=BigInt(1+rnd(150)),v=BigInt(1+rnd(150)),G=[BigInt(rnd(15)-7),1n],a=u,b=v;
  if(eps>=0)a*=beta**BigInt(eps);else b*=beta**BigInt(-eps);const t=gcd(a,b);a/=t;b/=t;
  assert(max(2n,b,a*norm(G))<=2n*max(u,v)*beta**BigInt(Math.abs(eps))*norm(G),"height bound");counts.defectHeightChecks++;
 }
 return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
