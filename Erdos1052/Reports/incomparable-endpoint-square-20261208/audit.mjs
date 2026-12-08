// Exact integer regressions; synthetic controls are not genuine H2 solutions.
function audit(){
 const abs=x=>x<0n?-x:x,prod=a=>a.reduce((s,x)=>s*x,1n),norm=a=>a.reduce((s,x)=>s+abs(x),0n);
 const trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a.length?a:[0n]};
 const zero=a=>a.length===1&&a[0]===0n;
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(v=>v*k)),sub=(a,b)=>add(a,sc(b,-1n));
 const mul=(a,b)=>{const z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const pp=a=>a.reduce(mul,[1n]),val=(a,x)=>a.reduceRight((s,v)=>s*x+v,0n);
 const eq=(a,b)=>zero(sub(a,b)),assert=(c,m)=>{if(!c)throw Error(m)},max=(a,b)=>a>b?a:b;
 const fact=n=>{let a=1n;for(let i=1;i<=n;i++)a*=BigInt(i);return a};
 const isqrt=n=>{assert(n>=0n,"negative square");if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let b=(a+n/a)>>1n;if(b>=a)return a;a=b;}};
 function vp(n,p){assert(n!==0n,"valuation zero");let k=0;while(n%p===0n){n/=p;k++;}return k;}
 let state=10521209;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 const counts={bottomTaylor:0,topTaylor:0,largeSquareControls:0,largeNonsquareControls:0,exactRootRecoveries:0,shiftedPowerControls:0,syntheticForests:0,genuineCuts:0,incomparablePairs:0,comparablePairs:0,discriminantIdentities:0,signChecks:0,coefficientBounds:0,valuationControls:0};
 function taylor(W,N){
   const a=isqrt(W[0]);assert(a>0n&&a*a===W[0],"constant square");
   const D=2n**BigInt(N)*fact(N)*a**BigInt(2*N),R=sub(W,[a*a]);let B=[0n],power=[1n],bn=1n;
   for(let j=0;j<=N;j++){
    if(j>0){power=mul(power,R).slice(0,N+1);bn*=BigInt(3-2*j);}
    const denom=2n**BigInt(j)*fact(j)*a**BigInt(2*j);
    assert(D*a*bn%denom===0n,"Taylor denominators");
    B=add(B,sc(power,D*a*bn/denom)).slice(0,N+1);
   }
   const E=sub(sc(W,D*D),mul(B,B));
   assert(E.slice(0,N+1).every(c=>c===0n),"Taylor order");
   const n=Math.max(W.length-1,N),H=max(2n,norm(W)),L=(2n*H*BigInt(n+1))**BigInt(4*(n+2));
   assert(D<=L&&norm(B)<=L&&norm(E)<=2n*L**3n,"Taylor height");
   return {D,B,E,L,a};
 }
 function largeX(beta,L){let x=beta;while(x<=L**8n)x*=beta;return x;}
 for(let t=0;t<64;t++){
  const beta=t%2?2n:5n,k=1+rnd(3),a=1+rnd(7);
  const F=[BigInt(a),...Array.from({length:k},()=>BigInt(1+rnd(9)))];
  for(const square of [true,false]){
   const W=square?mul(F,F):[BigInt(a*a),...Array(k-1).fill(0n),1n];
   // For nonsquare bottom controls use a^2 + X^k. A nonconstant monomial plus nonzero constant is not a square.
   const n=W.length-1,{D,B,E,L,a:b}=taylor(W,n),x=largeX(beta,L),w=val(W,x),y=isqrt(w);
   counts.bottomTaylor++;
   if(square){
    assert(y*y===w,"square control");const z=val(B,x),R=val(E,x);
    assert((D*y-z)*(D*y+z)===R&&R%(x**BigInt(n+1))===0n,"bottom identity");
    assert(vp(z,beta)===vp(D*b,beta),"constant valuation");
    assert(D*y===z||D*y===-z,"bottom exact recovery");counts.exactRootRecoveries++;counts.largeSquareControls++;
   }else{assert(y*y!==w,"bottom nonsquare");counts.largeNonsquareControls++;}
  }
  // Highest coefficient square, even degree: reciprocal Taylor polynomial.
  for(const square of [true,false]){
   const W=square?mul(F,F):[1n,...Array(2*k-1).fill(0n),1n],n=W.length-1,N=n/2;
   const rev=W.slice().reverse(),{D,B,L}=taylor(rev,N);
   const S=Array.from({length:N+1},(_,i)=>B[N-i]||0n),E=sub(sc(W,D*D),mul(S,S));
   assert(zero(E)||E.length-1<=N-1,"top residual degree");
   const x=largeX(beta,L),w=val(W,x),y=isqrt(w);
   counts.topTaylor++;
   if(square){assert(y*y===w&&D*y===val(S,x),"top exact recovery");counts.exactRootRecoveries++;counts.largeSquareControls++;}
   else{assert(y*y!==w,"top nonsquare");counts.largeNonsquareControls++;}
  }
  // Monomial shift plus parity substitution.
  const s=t%2,z=beta**BigInt(5+rnd(8)),x=beta**BigInt(s)*z*z,W=[0n,...sc(mul(F,F),beta**BigInt(s))];
  const y=isqrt(val(W,x));assert(y*y===val(W,x)&&y===beta**BigInt(s)*z*val(F,x),"shifted parity");counts.shiftedPowerControls++;
 }
 function forest(par,m,beta,x,C,kind){
  const r=par.length,kids=par.map((_,i)=>par.map((p,j)=>p===i?j:-1).filter(j=>j>=0)),roots=par.map((p,i)=>p<0?i:-1).filter(i=>i>=0);
  function root(vals){let f=Array(r);for(let i=r-1;i>=0;i--)f[i]=vals[i]*prod(kids[i].map(j=>f[j]))-1n;return {p:prod(roots.map(i=>f[i])),f}}
  const act=root(m);assert(act.f.every(p=>p>0n)&&m.every(q=>q>0n&&q%2n===0n),"positive forest");
  function ancestor(i,j){for(let k=par[j];k>=0;k=par[k])if(k===i)return true;return false;}
  for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){
   function f(u,v){const a=m.slice();a[i]=u;a[j]=v;return root(a).p;}
   const J=f(0n,0n),A=f(1n,0n)-J,B=f(0n,1n)-J,K=f(1n,1n)-J-A-B;
   const u=m[i],v=m[j],T=u*v,L=act.p-K*T-J;
   assert(L===A*u+B*v&&L*L-4n*A*B*T===(A*u-B*v)**2n,"discriminant");counts.discriminantIdentities++;
   const G=prod(m.filter((_,k)=>k!==i&&k!==j));
   assert([A,B,J,K].every(c=>abs(c)<=2n**BigInt(r)*G),"coefficient bound");counts.coefficientBounds+=4;
   if(!ancestor(i,j)&&!ancestor(j,i)){assert(A<0n&&B<0n&&L<0n&&T>0n,"incomparable sign");counts.incomparablePairs++;counts.signChecks+=3;}
   else{assert(ancestor(i,j)?B===0n&&A!==0n:A===0n&&B!==0n,"comparable");counts.comparablePairs++;}
  }
  counts[kind]++;
 }
 for(let t=0;t<180;t++){
   const r=2+rnd(12),beta=t%2?2n:5n,x=beta**BigInt(1+rnd(8)),par=Array.from({length:r},(_,i)=>i===0||rnd(4)===0?-1:rnd(i));
   const m=par.map(()=>2n*BigInt(1+rnd(13)));
   forest(par,m,beta,x,1n,"syntheticForests");
 }
 for(const [a,e,list] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
   const ps=list.map(BigInt),srcs=[2n**BigInt(a)+1n,5n**BigInt(e)+1n];
   assert(prod(srcs)*prod(ps.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(ps),"E");
   for(let z=0;z<2;z++){
    const src=srcs[z],beta=z?5n:2n;let nodes=[],pa=[];
    function visit(p,parent){let i=nodes.length;nodes.push(p);pa.push(parent);for(const q of ps)if((p+1n)%q===0n)visit(q,i);}
    for(const p of ps)if(src%p===0n)visit(p,-1);
    for(let mask=1;mask<(1<<nodes.length);mask++){
     const I=nodes.map((_,i)=>i).filter(i=>mask>>i&1);if(I.some(i=>pa[i]>=0&&!(mask>>pa[i]&1)))continue;
     const par=I.map(i=>I.indexOf(pa[i])),m=I.map(i=>(nodes[i]+1n)/prod(I.filter(j=>pa[j]===i).map(j=>nodes[j])));
     forest(par,m,beta,beta,src/prod(I.filter((_,j)=>par[j]<0).map(i=>nodes[i])),"genuineCuts");
    }
   }
 }
 for(let t=0;t<500;t++){
   const beta=t%2?5n:2n,i=rnd(50),j=rnd(50),a=beta**BigInt(i)*BigInt(1+rnd(20)),b=beta**BigInt(j)*BigInt(1+rnd(20));
   const u=vp(a,beta),v=vp(b,beta),z=vp(a+b,beta);
   assert(z>=Math.min(u,v)&&(u===v||z===Math.min(u,v)),"valuation balance");
   assert(Math.abs(u-v)<=Math.max(0,u+v-2*z),"defect identity");counts.valuationControls++;
 }
 return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
