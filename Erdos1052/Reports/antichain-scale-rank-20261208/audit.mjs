// Exact BigInt regressions; artificial P,Q are not actual leading truncations.
function audit(){
 const abs=x=>x<0n?-x:x,prod=a=>a.reduce((x,y)=>x*y,1n),norm=a=>a.reduce((x,y)=>x+abs(y),0n);
 let seed=8122026;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const lg=(n,b)=>{let k=0,t=1n;while(t<n){t*=b;k++}return k};
 const val=(p,x)=>p.reduceRight((s,a)=>s*x+a,0n);
 const counts={syntheticForests:0,genuineCuts:0,antichains:0,starTests:0,termChecks:0,clusters:0,singletonPartners:0,subtreeWeights:0,rootWeightChecks:0,narrowClusterControls:0,maxVertices:0,maxWidth:0};
 function check(beta,g,par,m,C,P,Q){
  const r=par.length,x=beta**BigInt(g),d=P.length-1;
  if(P[0]!==0n||P[d]<=0n||Q[0]<=0n||Q.some(a=>a<0n))throw Error("control polynomial");
  let children=Array.from({length:r},()=>[]),roots=[];
  for(let i=0;i<r;i++){if(par[i]<0)roots.push(i);else children[par[i]].push(i);}
  let f=Array(r),M=Array(r),H=Array(r),b=Array(r),h=Array(r),subs=Array(r),bs=Array(r);
  for(let i=r-1;i>=0;i--){
   let z=m[i],k=0;while(z%beta===0n){z/=beta;k++;}h[i]=k;b[i]=z;
   f[i]=m[i]*prod(children[i].map(j=>f[j]))-1n;M[i]=m[i]*prod(children[i].map(j=>M[j]));
   H[i]=h[i]+children[i].reduce((s,j)=>s+H[j],0);
   bs[i]=b[i]*prod(children[i].map(j=>bs[j]));
   subs[i]=(1<<i)|children[i].reduce((s,j)=>s|subs[j],0);
   if(f[i]<=0n||M[i]<f[i]+1n||M[i]!==bs[i]*beta**BigInt(H[i]))throw Error("subtree");
  }
  const Mt=prod(m),Ht=h.reduce((a,b)=>a+b,0),Pt=val(P,x),Qt=val(Q,x);
  if(Pt!==C*Mt||Qt!==C*prod(roots.map(i=>f[i])))throw Error("source");
  let ant=[];
  for(let mask=1;mask<(1<<r);mask++){
   let I=[];for(let i=0;i<r;i++)if(mask&(1<<i))I.push(i);
   if(I.some(i=>((subs[i]&mask)!==(1<<i))))continue;
   ant.push(I);
  }
  const L=Math.max(...ant.map(I=>I.length));
  if(L!==children.filter(c=>!c.length).length)throw Error("width");
  let chk=Mt;
  for(const I of ant)chk+=(I.length%2?-1n:1n)*Mt/prod(I.map(i=>M[i]));
  if(chk!==Qt/C)throw Error("antichain expansion");
  counts.antichains+=ant.length;counts.maxVertices=Math.max(counts.maxVertices,r);counts.maxWidth=Math.max(counts.maxWidth,L);
  for(let s=0;s<r;s++){
   let B=prod(b.filter((_,i)=>i!==s)),contains=subs.map(v=>!!(v&(1<<s)));
   let lambda=H.map((z,i)=>contains[i]?d*g-(Ht-z):z);
   if(roots.reduce((a,i)=>a+lambda[i],0)!==d*g)throw Error("root sum");
   counts.rootWeightChecks++;
   for(let i=0;i<r;i++){
    const z=contains[i]?C*(B/(bs[i]/b[s])):1n;
    if(contains[i]){
     if(M[i]*z*beta**BigInt(Ht-H[i])!==Pt)throw Error("star subtree");
    }else if(M[i]!==bs[i]*beta**BigInt(lambda[i]))throw Error("ordinary subtree");
    counts.subtreeWeights++;
   }
   let terms=[];
   const push=(c,e,I,j,src)=>{if(c!==0n)terms.push({c,e,I,j,src})};
   for(let k=0;k<Math.max(P.length,Q.length);k++)push(B*((P[k]||0n)-(Q[k]||0n)),k*g,[],0,true);
   for(const I of ant){
    const sign=I.length%2?-1n:1n, w=I.reduce((a,i)=>a+lambda[i],0),v=I.find(i=>contains[i]);
    if(v===undefined){
     const denom=prod(I.map(i=>bs[i]));if(B%denom!==0n)throw Error("denominator");
     for(let k=0;k<P.length;k++)push(sign*(B/denom)*P[k],k*g-w,I,d-k,false);
    }else{
     const comp=B/(bs[v]/b[s]),denom=prod(I.filter(i=>i!==v).map(i=>bs[i]));
     if(comp%denom!==0n)throw Error("complement");
     push(sign*C*B*(comp/denom),d*g-w,I,0,false);
    }
   }
   const N=B*B*BigInt(ant.length+1)*(norm(P)+norm(Q)+C),J=1+lg(N,beta),T=terms.length,Delta=T*J;
   if(terms.reduce((a,t)=>a+abs(t.c),0n)>N)throw Error("norm");
   let lo=Math.min(...terms.map(t=>t.e));
   if(terms.reduce((a,t)=>a+t.c*beta**BigInt(t.e-lo),0n)!==0n)throw Error("integer relation");
   terms.sort((a,b)=>a.e-b.e);
   let cl=[],clusters=[];
   for(const t of terms){if(cl.length&&t.e-cl.at(-1).e>=J){clusters.push(cl);cl=[];}cl.push(t);}
   if(cl.length)clusters.push(cl);
   let links=new Map();
   for(const c of clusters){
    const lo=c[0].e;
    if(c.reduce((a,t)=>a+t.c*beta**BigInt(t.e-lo),0n)!==0n)throw Error("cluster zero");
    const pos=c.find(t=>t.c>0n);
    for(const t of c.filter(t=>!t.src&&t.I.length===1&&t.j===0)){
     if(t.c>=0n||!pos)throw Error("singleton sign");
     const v=t.I[0],rhs=pos.src?d*g-pos.e:pos.I.reduce((a,i)=>a+lambda[i],0)+pos.j*g;
     if(Math.abs(lambda[v]-rhs)>Delta)throw Error("partner");
     if(!pos.src&&pos.I.length===1&&pos.j===0)throw Error("positive leading singleton");
     links.set(v,pos);counts.singletonPartners++;
    }
   }
   if(links.size!==r)throw Error("missing singleton");
   counts.starTests++;counts.termChecks+=T;counts.clusters+=clusters.length;
  }
 }
 function digits(n,x,zero){
   let out=[];while(n>0n){out.push(n%x);n/=x;}
   if(!out.length)out=[0n];
   if(!zero&&out[0]===0n){out[0]=x;let i=1;while(out[i]===0n){out[i]=x-1n;i++;}out[i]--;}
   while(out.length>1&&out.at(-1)===0n)out.pop();
   return out;
 }
 function control(beta,g,par,m,C){
  const r=par.length,x=beta**BigInt(g),f=Array(r);for(let i=r-1;i>=0;i--){f[i]=m[i]*prod(f.filter((_,j)=>par[j]===i))-1n;if(f[i]<=0n)return false;}
  const P=digits(C*prod(m),x,true),Q=digits(C*prod(f.filter((_,j)=>par[j]<0)),x,false);
  if(P[0]!==0n||P.length<2)return false;
  check(beta,g,par,m,C,P,Q);return true;
 }
 for(let t=0;t<180;t++){
  let r=1+rnd(10),beta=t%2?5n:2n,g=1+rnd(8);
  let par=Array.from({length:r},(_,i)=>i===0||rnd(4)===0?-1:rnd(i));
  let m=Array.from({length:r},()=>beta**BigInt(1+rnd(4))*BigInt(1+rnd(7)));
  m[r-1]*=beta**BigInt(g);
  if(control(beta,g,par,m,BigInt(1+rnd(7))))counts.syntheticForests++;
 }
 // Genuine complete-E forests, enumerate ancestor-closed nonempty high cuts.
 const inputs=[[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]];
 for(const [a,e,ps] of inputs){
  const p=ps.map(BigInt),N2=2n**BigInt(a)+1n,N5=5n**BigInt(e)+1n;
  if(N2*N5*prod(p.map(v=>v+1n))!==2n**BigInt(a+1)*5n**BigInt(e)*prod(p))throw Error("E");
  for(const [beta,S] of [[2n,N2],[5n,N5]]){
   let forest=[],pa=[];
   function walk(v,j){let i=forest.length;forest.push(v);pa.push(j);for(const q of p)if((v+1n)%q===0n)walk(q,i);}
   for(const q of p)if(S%q===0n)walk(q,-1);
   for(let mask=1;mask<(1<<forest.length);mask++){
    let I=forest.map((_,i)=>i).filter(i=>mask&(1<<i));
    if(I.some(i=>pa[i]>=0&&!(mask&(1<<pa[i]))))continue;
    let par=I.map(i=>I.indexOf(pa[i])),m=I.map(i=>(forest[i]+1n)/prod(I.filter(j=>pa[j]===i).map(j=>forest[j])));
    let C=S/prod(I.filter(i=>pa[i]===-1).map(i=>forest[i]));
    if(control(beta,1,par,m,C))counts.genuineCuts++;
   }
  }
 }
 // Test the abstract decreasing-weight recursion separately (not a forest identity).
 for(let t=0;t<1000;t++){
  const g=100000,Delta=1+rnd(20),r=1+rnd(20),lambda=[],k=[],err=[],dep=[];
  for(let i=0;i<r;i++){
   let I=(i>1&&rnd(2))?[rnd(i),rnd(i)]:[],j=I.length?rnd(2):1+rnd(3),eps=rnd(2*Delta+1)-Delta;
   let w=j*g+I.reduce((a,v)=>a+lambda[v],0)+eps,ki=j+I.reduce((a,v)=>a+k[v],0),di=1+Math.max(0,...I.map(v=>dep[v]));
   lambda.push(w);k.push(ki);dep.push(di);err.push(Math.abs(w-ki*g));
   if(err[i]>Delta*(2**di-1)||I.some(v=>lambda[v]>=w))throw Error("abstract recurrence");
   counts.narrowClusterControls++;
  }
 }
 return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
