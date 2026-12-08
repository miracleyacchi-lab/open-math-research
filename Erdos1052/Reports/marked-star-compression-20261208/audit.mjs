// Exact BigInt checks, artificial P,Q are not genuine leading truncations.
function audit(){
 const abs=x=>x<0n?-x:x,prod=a=>a.reduce((s,x)=>s*x,1n),norm=a=>a.reduce((s,x)=>s+abs(x),0n);
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const max=(a,b)=>a>b?a:b,assert=(v,m)=>{if(!v)throw Error(m)};
 const trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(v=>v*k)),sub=(a,b)=>add(a,sc(b,-1n));
 const mul=(a,b)=>{let z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const pp=a=>a.reduce(mul,[1n]),val=(a,x)=>a.reduceRight((s,c)=>s*x+c,0n);
 const ceilLog=(n,b)=>{let j=0,t=1n;while(t<n){t*=b;j++}return j};
 let seed=105220261209;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const counts={syntheticPaths:0,syntheticForests:0,genuineCutStarSystems:0,starSystems:0,markedRows:0,unmarkedRows:0,positiveRootFactors:0,antichains:0,forestTerms:0,pathTerms:0,zeroClusters:0,adjacentRows:0,sourceRankChecks:0,determinantBounds:0,pathCycleChecks:0,pathCycleWitnesses:0,productCancellationChecks:0,maxVertices:0,maxMarks:0};
 function rank(A){
  if(!A.length||!A[0].length)return 0;
  A=A.map(a=>a.slice());let r=0;
  for(let j=0;j<A[0].length&&r<A.length;j++){
   let i=r;while(i<A.length&&A[i][j]===0n)i++;
   if(i===A.length)continue;[A[r],A[i]]=[A[i],A[r]];
   for(i=r+1;i<A.length;i++){let q=A[i][j];if(!q)continue;let p=A[r][j];A[i]=A[i].map((v,k)=>p*v-q*A[r][k]);let d=A[i].reduce(gcd,0n);if(d>1n)A[i]=A[i].map(v=>v/d);}
   r++;
  }return r;
 }
 function clusters(terms,J,beta){
  terms=terms.filter(t=>t.c!==0n).sort((a,b)=>a.e-b.e);
  let groups=[],G=[];
  for(const t of terms){if(G.length&&t.e-G.at(-1).e>=J){groups.push(G);G=[];}G.push(t);}
  if(G.length)groups.push(G);
  for(const G of groups){const lo=G[0].e;assert(G.reduce((s,t)=>s+t.c*beta**BigInt(t.e-lo),0n)===0n,"zero cluster");counts.zeroClusters++;}
  return groups;
 }
 function test(beta,g,par,star,h,F,den,m,C,P,Q,kind){
  const x=beta**BigInt(g),r=par.length,I=par.map((_,i)=>i),known=I.filter(i=>i!==star),marks=known.filter(i=>h[i]>0),k=marks.length;
  const kids=par.map((_,i)=>I.filter(j=>par[j]===i)),roots=I.filter(i=>par[i]<0);
  let f=Array(r),submask=Array(r);
  for(let i=r-1;i>=0;i--){f[i]=m[i]*prod(kids[i].map(j=>f[j]))-1n;assert(f[i]>0n,"positive labels");submask[i]=(1<<i)|kids[i].reduce((s,j)=>s|submask[j],0);}
  const D=prod(known.map(i=>den[i])),B0=pp(known.map(i=>F[i])),M=prod(known.map(i=>max(2n,max(norm(F[i]),den[i]))));
  const Y=marks.reduce((s,i)=>s+h[i],0);
  assert(known.every(i=>val(F[i],x)*beta**BigInt(h[i])===den[i]*m[i]),"known evaluation");
  assert(val(P,x)===C*prod(m)&&val(Q,x)===C*prod(roots.map(i=>f[i])),"source");
  assert(P[0]===0n&&Q[0]>0n&&val(Q,x)>0n&&val(B0,x)>0n,"control");
  assert(D*val(P,x)===C*m[star]*val(B0,x)*beta**BigInt(Y),"star product");counts.productCancellationChecks++;
  counts.starSystems++;counts.markedRows+=k;counts.unmarkedRows+=known.length-k;counts.maxVertices=Math.max(counts.maxVertices,r);counts.maxMarks=Math.max(counts.maxMarks,k);
  let ant=[];
  for(let mask=0;mask<(1<<r);mask++){
   const chosen=I.filter(i=>mask>>i&1);
   if(chosen.some(i=>(submask[i]&mask)!==(1<<i)))continue;
   const union=chosen.reduce((s,j)=>s|submask[j],0);
   ant.push({chosen,complement:I.filter(i=>!(union>>i&1))});
  }
  counts.antichains+=ant.length;
  const N=M*M*(BigInt(ant.length)*(C+norm(P))+norm(Q)),J=1+ceilLog(N,beta),T=[];
  function push(poly,c,pow){poly.forEach((v,j)=>{if(v){let e=j*g+pow.reduce((s,a,t)=>s+a*h[marks[t]],0);T.push({c:c*v,j,pow,e});}})}
  for(const {chosen,complement} of ant){
   const incl=complement.filter(i=>i!==star),co=D/prod(incl.map(i=>den[i])),Fpart=pp(incl.map(i=>F[i])),sign=chosen.length%2?-1n:1n;
   if(complement.includes(star))push(mul(P,Fpart),sign*D*co,marks.map(i=>incl.includes(i)?1:0));
   else push(mul(B0,Fpart),sign*C*co,marks.map(i=>1+(incl.includes(i)?1:0)));
  }
  push(mul(B0,Q),-D,marks.map(()=>1));
  assert(T.reduce((s,t)=>s+abs(t.c),0n)<=N,"forest norm");counts.forestTerms+=T.length;
  let rows=[];
  for(const G of clusters(T,J,beta))for(let i=1;i<G.length;i++){
   const a=G[i-1],b=G[i],row=[BigInt(b.j-a.j),...b.pow.map((q,j)=>BigInt(q-a.pow[j]))],delta=b.e-a.e;
   assert(row.slice(1).every(a=>abs(a)<=2n)&&row[0]*BigInt(g)+row.slice(1).reduce((s,c,j)=>s+c*BigInt(h[marks[j]]),0n)===BigInt(delta),"adjacent row");
   rows.push(row);counts.adjacentRows++;
  }
  assert(rank(rows)===rank(rows.map(row=>row.slice(1)))+1,"source coordinate independent");counts.sourceRankChecks++;
  assert(BigInt(g)**2n<=4n**BigInt(k)*BigInt(k+1)**BigInt(k+1)*BigInt(J-1)**2n,"determinant bound");counts.determinantBounds++;
  if(par.every((p,i)=>p===i-1)){
   const left=marks.filter(i=>i<star),right=marks.filter(i=>i>star);
   const Np=M*M*(BigInt(r+1)*norm(P)+norm(Q)+BigInt(r)*C),Jp=1+ceilLog(Np,beta),T=[];
   function emit(poly,c,id,e0){poly.forEach((v,j)=>{if(v)T.push({c:c*v,j,id,e:j*g+e0});})}
   emit(mul(B0,sub(P,Q)),D,0,0);
   // j is the number of factors in a prefix; prefix j=0 is empty.
   for(let j=0;j<r;j++){
    if(j<=star){
     const pref=known.filter(i=>i<j),id=left.filter(i=>i<j).length;
     emit(mul(B0,pp(pref.map(i=>F[i]))),-C*(D/prod(pref.map(i=>den[i]))),id,pref.reduce((s,i)=>s+h[i],0));
    }else{
     const tail=known.filter(i=>i>=j),n=right.filter(i=>i>=j).length,id=n?left.length+n:0;
     emit(mul(P,pp(known.filter(i=>i<j).map(i=>F[i]))),-D*prod(tail.map(i=>den[i])),id,-tail.reduce((s,i)=>s+h[i],0));
    }
   }
   assert(T.reduce((s,t)=>s+abs(t.c),0n)<=Np,"path norm");counts.pathTerms+=T.length;
   let adj=Array.from({length:k+1},()=>[]);
   for(const G of clusters(T,Jp,beta))for(let j=1;j<G.length;j++){let a=G[j-1],b=G[j],ell=b.j-a.j,delta=b.e-a.e;adj[a.id].push([b.id,ell,delta]);adj[b.id].push([a.id,-ell,-delta]);}
   let pot=Array(k+1).fill(null),ds=Array(k+1).fill(0),pa=Array(k+1).fill(-1),depth=Array(k+1).fill(0),witness=false;
   for(let j=0;j<=k;j++)if(pot[j]===null){pot[j]=0;let q=[j];for(let a=0;a<q.length;a++){let v=q[a];for(const [w,l,del] of adj[v]){
    if(pot[w]===null){pot[w]=pot[v]-l;ds[w]=ds[v]+del;pa[w]=v;depth[w]=depth[v]+1;q.push(w);}
    else if(l+pot[w]-pot[v]!==0){
     let u=v,t=w,len=1;while(depth[u]>depth[t]){u=pa[u];len++;}while(depth[t]>depth[u]){t=pa[t];len++;}while(u!==t){u=pa[u];t=pa[t];len+=2;}
     assert((l+pot[w]-pot[v])*g===del-ds[w]+ds[v]&&len<=k+1&&Math.abs(del-ds[w]+ds[v])<=len*(Jp-1),"cycle bound");
     witness=true;counts.pathCycleWitnesses++;
    }
   }}}
   assert(witness&&g<=(k+1)*(Jp-1),"compressed path bound");counts.pathCycleChecks++;
  }
  counts[kind]++;
 }
 for(let t=0;t<150;t++){
  const r=1+rnd(10),beta=t%2?2n:5n,g=2+rnd(7),x=beta**BigInt(g),par=Array.from({length:r},(_,i)=>t%2===0?i-1:i===0||rnd(4)===0?-1:rnd(i)),I=par.map((_,i)=>i),star=rnd(r);
  const h=I.map(i=>i===star?0:rnd(3)?0:1+rnd(6)),den=I.map(()=>BigInt(1+rnd(3))),F=I.map(i=>rnd(3)?[2n*den[i]*BigInt(1+rnd(5))]:[2n*den[i]*BigInt(-1-rnd(2)),2n*den[i]]);
  const known=I.filter(i=>i!==star),D=prod(known.map(i=>den[i])),m=I.map(i=>i===star?2n*D*x*BigInt(1+rnd(4)):val(F[i],x)*beta**BigInt(h[i])/den[i]),C=BigInt(1+rnd(5)),Y=known.reduce((s,i)=>s+h[i],0);
  let f=Array(r);for(let i=r-1;i>=0;i--)f[i]=m[i]*prod(I.filter(j=>par[j]===i).map(j=>f[j]))-1n;
  const B0=pp(known.map(i=>F[i])),P=mul(B0,[0n,C*(m[star]/(D*x))*beta**BigInt(Y)]),Q=[C*prod(I.filter(i=>par[i]<0).map(i=>f[i]))];
  counts.positiveRootFactors+=known.filter(i=>F[i].length>1&&F[i][0]<0n).length;
  test(beta,g,par,star,h,F,den,m,C,P,Q,t%2===0?"syntheticPaths":"syntheticForests");
 }
 for(const [a,e,ls] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
  const ps=ls.map(BigInt),srcs=[2n**BigInt(a)+1n,5n**BigInt(e)+1n];
  assert(prod(srcs)*prod(ps.map(p=>p+1n))===2n**BigInt(a+1)*5n**BigInt(e)*prod(ps),"E");
  for(let z=0;z<2;z++){
   const beta=z?5n:2n,src=srcs[z];let nodes=[],pa=[];
   function visit(p,parent){let i=nodes.length;nodes.push(p);pa.push(parent);for(const q of ps)if((p+1n)%q===0n)visit(q,i);}
   for(const p of ps)if(src%p===0n)visit(p,-1);
   for(let mask=1;mask<(1<<nodes.length);mask++){
    const I=nodes.map((_,i)=>i).filter(i=>mask>>i&1);if(I.some(i=>pa[i]>=0&&!(mask>>pa[i]&1)))continue;
    const par=I.map(i=>I.indexOf(pa[i])),m=I.map(i=>(nodes[i]+1n)/prod(I.filter(j=>pa[j]===i).map(j=>nodes[j]))),C=src/prod(I.filter((_,j)=>par[j]<0).map(i=>nodes[i]));
    const V=C*prod(m);if(V%beta)continue;
    for(let star=0;star<m.length;star++){
     let F=[],h=[],den=m.map(()=>1n);for(let i=0;i<m.length;i++){let v=m[i],n=0;if(i!==star&&rnd(2))while(v%beta===0n){v/=beta;n++;}F.push([v]);h.push(n);}
     test(beta,1,par,star,h,F,den,m,C,[0n,V/beta],[src],"genuineCutStarSystems");
    }
   }
  }
 }
 return counts;
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nonrepeat");console.log(JSON.stringify(a,null,2));
