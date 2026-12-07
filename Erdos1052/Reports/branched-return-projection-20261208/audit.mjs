function audit(){
 const pow=n=>1n<<BigInt(n),abs=n=>n<0n?-n:n;
 const ok=(q,m)=>{if(!q)throw Error(m)};
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 const bit=n=>n===0n?0:abs(n).toString(2).length,clog=n=>n<=1n?0:bit(n-1n);
 const prod=xs=>xs.reduce((a,b)=>a*b,1n);
 const fact=n=>{let z=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n))while(n%p===0n){z.push(p);n/=p}if(n>1n)z.push(n);return z};
 let seed=771208n;const rand=n=>{seed=(seed*1664525n+1013904223n)%pow(32);return Number(seed%BigInt(n))};
 const counts={sourceProfiles:0,polynomialNodes:0,projections:0,normBounds:0,cofactorTriggers:0,transformedPolynomials:0,degenerateSkeletons:0,degenerateDerivatives:0,degenerateCongruences:0,carryProfiles:0,clusterSystems:0,clusterBlocks:0,positiveDirections:0,actualBalances:0,pureCuts:0,actualExactReturns:0,actualMultileafExactReturns:0,pathEnvelopes:0};
 function add(P,k,c){let x=(P.get(k)??0n)+c;if(x===0n)P.delete(k);else P.set(k,x)}
 function mul(P,Q){let z=new Map();for(let [i,c] of P)for(let [j,d] of Q){ok((i&j)===0,"disjoint polynomial variables");add(z,i|j,c*d)}return z}
 function scale(P,m){return new Map([...P].map(([k,c])=>[k,c*m]))}
 function evaluate(P,x){let ans=0n;for(let [m,c] of P){let v=c;for(let i=0;i<x.length;i++)if(m&(1<<i))v*=x[i];ans+=v}return ans}
 const norm=P=>[...P.values()].reduce((s,x)=>s+abs(x),0n);
 function poly(rows,roots,L){let f=[];for(let i=0;i<rows.length;i++){let w=rows[i],p;if(i<L)p=new Map([[0,-1n],[1<<i,1n]]);else{p=new Map([[0,1n]]);for(let j of w.ch)p=mul(p,f[j]);p=scale(p,pow(w.h)*w.A);add(p,0,-1n)}f.push(p);counts.polynomialNodes++}let p=new Map([[0,1n]]);for(let j of roots)p=mul(p,f[j]);return p}
 function shape(rows,roots,L,C,b,requireGrowth){
  let B=prod(rows.slice(L).map(w=>w.A)),K=rows.slice(L).reduce((s,w)=>s+w.h,0),J=L+2*K+clog(B)+2,N=pow(b)+1n;
  let A=rows.slice(0,L).map(w=>w.A),hs=rows.slice(0,L).map(w=>w.h),x=A.map((q,i)=>q*pow(hs[i]));
  let P=poly(rows,roots,L),P0=P.get(0)??0n;
  ok(norm(P)<=pow(L+2*K)*B&&P0%2n!==0n,"polynomial norm/oddness");counts.normBounds++;
  let labels=[];for(let i=0;i<rows.length;i++){let w=rows[i];labels.push(pow(w.h)*w.A*prod(w.ch.map(j=>labels[j]))-1n)}
  ok(evaluate(P,x)===prod(roots.map(j=>labels[j])),"forest polynomial");
  if(requireGrowth){ok(C*B*prod(A)===N,"old source");ok(labels.every(p=>p>pow(b)),"growth")}
  let a=b+K+hs.reduce((s,t)=>s+t,0),res=C*evaluate(P,x)-pow(a)-1n;
  let ord=hs.map((v,i)=>i).sort((i,j)=>hs[i]-hs[j]);let S=0,partial=Array(L).fill(0n);
  for(let k=0;k<L;k++){
    let j=ord[k],v=C*evaluate(P,partial)-1n;
    ok((res-v)%pow(hs[j])===0n,"projection congruence");
    if(k&&requireGrowth){
      ok(abs(C*evaluate(P,partial))>1n,"active leaf projection");
      ok(abs(v)<pow(b+2*K+S+1),"projection size");
      if(res===0n)ok(hs[j]<=b+2*K+S,"ordered bound")
    }
    partial[j]=x[j];S+=hs[j];counts.projections++;
  }
  let m=hs[ord[0]],U=pow(m);
  if(requireGrowth&&C*P0!==1n&&res%U===0n){
    let g=C===1n?0:clog(C-1n);ok(C===1n||C===pow(g)+1n,"cofactor type");ok(C<=pow(J)&&m<=2*J,"cofactor height");counts.cofactorTriggers++;
    let i0=ord[0],V=N/A[i0];ok(V<U&&V<pow(2*J),"protected denominator");
    let newOrd=[i0,...ord.slice(1)],Q=new Map();
    for(let [mask,coeff] of P){
      let c=coeff*C,nmask=0;
      for(let j=1;j<L;j++)if(mask&(1<<newOrd[j])){nmask|=1<<j;c*=A[newOrd[j]]}
      if(mask&(1<<i0)){add(Q,nmask,c*U);add(Q,nmask|1,c*U)}else add(Q,nmask,c*V);
    }
    add(Q,0,-V);add(Q,(1<<L)-1,-V*pow(m+K));
    let y=[pow(b),...newOrd.slice(1).map(j=>pow(hs[j]))];
    ok(evaluate(Q,y)===V*res&&norm(Q)<pow(6*J+3),"substitution norm/equality");counts.transformedPolynomials++;
  }
  if(C*P0===1n){
    ok(C===1n&&B===1n&&rows.slice(L).every(w=>w.h===1&&w.A===1n&&w.ch.filter(j=>j<L).length%2===0),"degenerate skeleton");
    let parent=Array(rows.length).fill(-1);for(let i=L;i<rows.length;i++)for(let j of rows[i].ch)parent[j]=i;
    for(let j=0;j<L;j++){let d=0,q=j;while(parent[q]>=0){d++;q=parent[q]}ok(P.get(1<<j)===-pow(d),"linear coefficient");counts.degenerateDerivatives++}
    counts.degenerateSkeletons++;
    if(L>=2&&res%pow(hs[ord[1]])===0n){let d=0,q=ord[0];while(parent[q]>=0){d++;q=parent[q]}ok(hs[ord[1]]<=m+d,"second bottom");counts.degenerateCongruences++}
  }
  if(requireGrowth&&res===0n){
    ok(m<=b+bit(BigInt(5*L))-1,"first height from abundance");
    ok(BigInt(a)<=pow(L)*BigInt(b)+(pow(L)-1n)*BigInt(K)+pow(L-1)*BigInt(bit(BigInt(5*L))-1),"general bound");
  }
  return {P0:String(P0),a,K,L,res:String(res)}
 }
 for(let t=0;t<1600;t++){
  let b=2+rand(25),L=2+rand(4),g=0;for(let j=1;j<b;j++)if(b%j===0&&(b/j)%2===1&&rand(3)===0){g=j;break}
  let C=g?pow(g)+1n:1n,rows=Array.from({length:L},()=>({h:1,A:1n,ch:[]})),roots=rows.map((_,i)=>i);
  for(let j=0,n=1+rand(5);j<n;j++){
    let ch=roots.filter(()=>rand(3)===0);if(!ch.length)ch=[roots[rand(roots.length)]];
    roots=roots.filter(i=>!ch.includes(i));roots.push(rows.length);rows.push({h:1+rand(5),A:1n,ch});
  }
  for(let q of fact((pow(b)+1n)/C))rows[rand(rows.length)].A*=q;
  for(let i=0;i<L;i++){while(pow(rows[i].h)*rows[i].A-1n<=pow(b))rows[i].h++;rows[i].h+=rand(5)}
  shape(rows,roots,L,C,b,true);counts.sourceProfiles++;
 }
 // Explicit degenerate skeletons: an even-bottom star followed by arbitrary unit ancestors.
 for(let L of [2,4,6,8])for(let t=0;t<30;t++){
  let b=4+rand(12),rows=Array.from({length:L},()=>({h:1,A:1n,ch:[]}));
  for(let q of fact(pow(b)+1n))rows[rand(L)].A*=q;
  for(let i=0;i<L;i++){while(pow(rows[i].h)*rows[i].A-1n<=pow(b))rows[i].h++;rows[i].h+=rand(6)}
  let roots=rows.map((_,i)=>i);rows.push({h:1,A:1n,ch:roots});roots=[rows.length-1];
  for(let j=0,n=rand(5);j<n;j++){rows.push({h:1,A:1n,ch:roots});roots=[rows.length-1]}
  shape(rows,roots,L,1n,b,true);counts.sourceProfiles++;
 }
 // Carry lemma: a sum of L powers with minimum exponent zero has valuation <= L-1.
 for(let t=0;t<10000;t++){
  let L=1+rand(30),s=[0,...Array.from({length:L-1},()=>rand(80))],v=s.reduce((z,j)=>z+pow(j),0n);
  let valuation=0;while(v%2n===0n){v/=2n;valuation++}ok(valuation<=L-1,"carry");
  let k=L+rand(8),terms=s.map(j=>pow(j)*(1n+pow(k)*BigInt(rand(100))));
  let z=terms.reduce((s,q)=>s+q,0n),min=0;while(z%2n===0n){z/=2n;min++}ok(min===valuation,"large dyadic carry");counts.carryProfiles++;
 }
 // Exact rational Gaussian elimination, independent of the forest model.
 const R=(n,d=1n)=>{if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]};
 const plus=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],times=(a,b)=>R(a[0]*b[0],a[1]*b[1]),divide=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
 const factorial=n=>{let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v};
 for(let t=0;t<800;t++){
  let L=2+rand(4),u=Array.from({length:L},()=>10000000+rand(8)),P=new Map();
  const exp=m=>u.reduce((s,v,i)=>s+((m>>i)&1)*v,0);
  for(let w=1;w<L;w++){
   let masks=Array.from({length:1<<L},(_,i)=>i).filter(i=>i.toString(2).replace(/0/g,"").length===w);
   for(let j=0;j<1+rand(3);j++){let x=masks[rand(masks.length)],y=masks[rand(masks.length)];if(x===y)continue;let d=exp(x)-exp(y);if(d>=0){add(P,x,1n);add(P,y,-pow(d))}else{add(P,x,pow(-d));add(P,y,-1n)}}
  }
  if(!P.size)continue;
  let W=bit(norm(P))+1,terms=[...P].sort((a,b)=>exp(a[0])-exp(b[0])),blocks=[];
  for(let term of terms){if(!blocks.length||exp(term[0])-exp(blocks.at(-1).at(-1)[0])>=W)blocks.push([]);blocks.at(-1).push(term)}
  let mat=[];
  for(let block of blocks){
   let m0=block[0][0],e0=exp(m0),v=block.reduce((s,[m,c])=>s+c*pow(exp(m)-e0),0n);ok(v===0n,"cluster cancellation");
   for(let [m,c] of block.slice(1))mat.push([...u.map((_,i)=>R(BigInt(((m>>i)&1)-((m0>>i)&1)))),R(BigInt(exp(m)-e0))]);
   counts.clusterBlocks++;
  }
  let rank=0,piv=[];
  for(let j=0;j<L;j++){let p=mat.findIndex((row,i)=>i>=rank&&row[j][0]!==0n);if(p<0)continue;[mat[rank],mat[p]]=[mat[p],mat[rank]];let z=mat[rank][j];mat[rank]=mat[rank].map(x=>divide(x,z));for(let i=0;i<mat.length;i++)if(i!==rank&&mat[i][j][0]!==0n){let q=mat[i][j];mat[i]=mat[i].map((x,k)=>plus(x,neg(times(q,mat[rank][k]))))}piv.push(j);rank++}
  let y=Array.from({length:L},()=>R(0n));for(let i=0;i<rank;i++)y[piv[i]]=mat[i][L];
  let cap=factorial(L)*BigInt((1<<L)*W);ok(y.every(q=>abs(q[0])<=cap*q[1]),"Cramer cap");
  let d=y.map((q,i)=>plus(R(BigInt(u[i])),neg(q)));
  ok(d.every(q=>q[0]>0n),"positive kernel direction");
  let slope=m=>d.reduce((s,q,i)=>((m>>i)&1)?plus(s,q):s,R(0n));
  for(let block of blocks){let z=slope(block[0][0]);for(let [m] of block)ok(plus(slope(m),neg(z))[0]===0n,"common slope")}
  counts.clusterSystems++;counts.positiveDirections++;
 }
 // Exact path envelope via rational cross multiplication.
 for(let t=0;t<1600;t++){let p=3n+2n*BigInt(rand(1000)),q=p,num=p+1n,den=p;for(let j=0,n=rand(12);j<n;j++){q=BigInt(2+rand(20))*q-1n;num*=q+1n;den*=q}ok(num*(p-1n)<=den*(p+1n),"path envelope");counts.pathEnvelopes++}
 function forest(base,a){let rows=new Map(),roots=[];function visit(p){ok(!rows.has(String(p)),"unique supply");let fs=fact(p+1n),h=fs.filter(q=>q===2n).length,w=fs.filter(q=>q===5n).length,ch=fs.filter(q=>q!==2n&&q!==5n);ok(new Set(ch.map(String)).size===ch.length,"no ordinary square");rows.set(String(p),{h,w,ch});ch.forEach(visit)}
 for(let p of fact(base**BigInt(a)+1n))if(p!==2n&&p!==5n){roots.push(p);visit(p)}return {rows,roots}}
 let actual=[];
 for(let [a,e] of [[2,1],[6,1],[18,4]]){
  let D=forest(2n,a),F=forest(5n,e),all=[...D.rows.keys(),...F.rows.keys()];ok(new Set(all).size===all.length,"disjoint E");ok((pow(a)+1n)*(5n**BigInt(e)+1n)*prod(all.map(p=>BigInt(p)+1n))===pow(a+1)*5n**BigInt(e)*prod(all.map(BigInt)),"E");counts.actualBalances++;
  let P=[...D.rows.keys()].map(BigInt).sort((x,y)=>x<y?-1:1),details=[];
  for(let mask=1;mask<(1<<P.length);mask++){
   let removed=new Set(P.filter((_,i)=>mask&(1<<i)).map(String));
   if([...removed].some(p=>D.rows.get(p).w!==0))continue;
   if(P.some(p=>!removed.has(String(p))&&D.rows.get(String(p)).ch.some(q=>removed.has(String(q)))))continue;
   let H=[...removed].reduce((s,p)=>s+D.rows.get(p).h,0),b=a-H,c=fact(pow(a)+1n).filter(q=>q===5n).length;
   if(b<2)continue;
   let U=P.filter(p=>removed.has(String(p))),leaves=U.filter(p=>D.rows.get(String(p)).ch.every(q=>!removed.has(String(q))));
   let top=U.filter(p=>!U.some(q=>D.rows.get(String(q)).ch.includes(p)));
   let order=[...leaves,...U.filter(p=>!leaves.includes(p))],rows=order.map(p=>{let w=D.rows.get(String(p));return {h:w.h,A:prod(w.ch.filter(q=>!removed.has(String(q)))),ch:w.ch.filter(q=>removed.has(String(q))).map(q=>order.indexOf(q))}});
   let C=5n**BigInt(c)*prod(D.roots.filter(p=>!removed.has(String(p)))),N=C*prod(rows.map(w=>w.A)),delta=N-pow(b);
   ok(delta>0n,"positive cut");counts.pureCuts++;
   let pol=poly(rows,top.map(p=>order.indexOf(p)),leaves.length);ok(C*evaluate(pol,rows.slice(0,leaves.length).map(w=>pow(w.h)*w.A))===pow(a)+1n,"actual cut polynomial");
   if(delta===1n){counts.actualExactReturns++;if(leaves.length>=2)counts.actualMultileafExactReturns++;shape(rows,top.map(p=>order.indexOf(p)),leaves.length,C,b,true);details.push({b,L:leaves.length,H})}
  }
  actual.push({a,e,exactPureReturns:details})
 }
 return {counts,actual,scope:"All synthetic profiles are arithmetic models, not asserted genuine prime forests or exact solutions. Exact E controls all outside H2. Cluster systems test linear arithmetic with constructed cancellations, not the existence of H2 transitions. No finite regression substitutes for proof."}
}
console.log(JSON.stringify(audit(),null,2));
