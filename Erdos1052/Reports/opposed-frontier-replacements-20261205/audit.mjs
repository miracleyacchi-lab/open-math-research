function audit(){
 const counts={primeTests:0,localTrees:0,forestPairs:0,pathProductIdentities:0,pairedPaths:0,unpairedPaths:0,wideGap:0,threeGap:0,nearParents:0,pureFirstPairs:0,oppositeLabelChecks:0,localBinarySources:0,rejectedSources:0,sameTransferSourcePairs:0,incomparableSourcePairs:0,pureDifferenceSourcePairs:0,exactCancellationChecks:0,constructedCancellationProfiles:0,cofactorThresholds:0,sourceMinChecks:0,tailChecks:0};
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],prod=a=>a.reduce(mul,Q(1)),pow=(b,e)=>BigInt(b)**BigInt(e),str=a=>a[1]===1n?String(a[0]):a[0]+"/"+a[1],ck=(x,m)=>{if(!x)throw Error(m)},ell=x=>x.toString(2).length-1;
 const cache=new Map();
 function prime(p){if(cache.has(String(p)))return cache.get(String(p));counts.primeTests++;let ok=p>=2n;if(ok&&p!==2n&&p%2n===0n)ok=false;if(ok)for(let d=3n;d*d<=p;d+=2n)if(p%d===0n){ok=false;break}cache.set(String(p),ok);return ok}
 function ordinary(p){return p!==2n&&p!==5n&&prime(p)}
 function factors(x){let a=[];for(let d=2n;d*d<=x;d+=d===2n?1n:2n)while(x%d===0n){a.push(d);x/=d}if(x>1n)a.push(x);return a}
 const fprod=S=>prod([...S.values()].map(x=>Q(x.p+1n,x.p)));
 const total=(S,k)=>[...S.values()].reduce((s,x)=>s+x[k],0);
 function closure(roots){
  const m=new Map();let ok=true;
  function add(p){if(p===2n||p===5n||m.has(String(p))){ok=false;return}let y=p+1n,h=0,w=0;while(y%2n===0n){y/=2n;h++}while(y%5n===0n){y/=5n;w++}let ch=factors(y);m.set(String(p),{p,h,w,ch});for(let q of ch)add(q)}
  for(let p of roots)add(p);return ok?m:null;
 }
 function tail(M){
  let v=Q(0),t=1n;
  while(t<=2n*M){let H=ell(2n*M/t);v=add(v,add(Q(2n*BigInt(H),M),Q(4,pow(2,H)*t)));t*=5n}
  return add(v,Q(5,t));
 }
 function cutoff(p,den){let M=2n;while(M<2n*p||cmp(mul(Q(2),tail(M)),Q(1,BigInt(den)*p))>0n)M*=2n;return M}
 function partition(D,I,side){
  const A=new Map([...D].filter(([k])=>!I.has(k))),selected=new Set(),first=new Map();
  for(let [k,x] of A){const c=x.ch.filter(p=>A.has(String(p)));if(c.length){first.set(k,String(c[0]));selected.add(String(c[0]))}}
  const paths=new Map();
  for(let [k] of A)if(!selected.has(k)){
    let list=[];for(let j=k;j!==undefined;j=first.get(j))list.push(A.get(j));
    list.reverse();let p=list[0],anchors=p.ch.filter(q=>I.has(String(q)));
    let tag=anchors.length?"a:"+String(anchors[0]):side+":"+String(p.p);
    ck(!paths.has(tag),"unique anchor");paths.set(tag,{list,p:p.p,regular:p.w===0&&p.ch.length===1&&anchors.length===1,anchor:anchors[0],F:prod(list.map(x=>Q(x.p+1n,x.p)))});
    ck(cmp(paths.get(tag).F,Q(p.p+1n,p.p-1n))<=0n,"path envelope");
    if(p.p%3n===2n&&list.length>=2)ck(list[1].p+1n>=4n*p.p,"3 supplier next multiplier");
  }
  ck(cmp(prod([...paths.values()].map(x=>x.F)),fprod(A))===0n,"path partition");counts.pathProductIdentities++;
  return {A,paths};
 }
 function compare(D,E){
  const I=new Map([...D].filter(([k])=>E.has(k))),A=partition(D,I,"old"),B=partition(E,I,"new"),rows=[];
  for(let tag of new Set([...A.paths.keys(),...B.paths.keys()])){
   let x=A.paths.get(tag),y=B.paths.get(tag),p=x&&y?(x.p<y.p?x.p:y.p):(x||y).p,q=x&&y?(x.p>y.p?x.p:y.p):null;
   const R=div(y?.F??Q(1),x?.F??Q(1));let k=0;
   if(!x||!y){k=1;counts.unpairedPaths++}
   else {
    counts.pairedPaths++;ck(p!==q,"disjoint unmatched sets");
    if(q+1n>=4n*(p+1n)){k=2;counts.wideGap++}
    else if(q%3n===2n&&q+1n>=2n*(p+1n)){k=4;counts.threeGap++}
    else {counts.nearParents++;ck(q+1n<4n*(p+1n),"near parent alternative")}
    if(x.regular&&y.regular){
     ck(x.anchor===y.anchor,"shared actual child");counts.pureFirstPairs++;
     ck(k>0,"pure first steps force gap");
     if(x.anchor!==3n)ck(q+1n>=4n*(p+1n),"parity for anchor not 3");
     else ck(q%3n===2n,"3 supplier");
    }
   }
   if(k){let earlyNew=!x||y&&y.p<x.p;const rr=earlyNew?R:div(Q(1),R);ck(cmp(rr,add(Q(1),Q(1,BigInt(k)*p)))>=0n,"exact signed gap");counts.oppositeLabelChecks++}
   rows.push({p,q,k,R,sign:cmp(R,Q(1)),x,y});
  }
  rows.sort((a,b)=>a.p<b.p?-1:a.p>b.p?1:0);
  const ratio=div(fprod(B.A),fprod(A.A));
  ck(cmp(prod(rows.map(x=>x.R)),ratio)===0n,"paired product telescope");
  counts.forestPairs++;
  return {I,A,B,rows,ratio};
 }
 // Genuine local prime forests, not required to have actual source roots.
 const pool=[];
 for(let p=3n;p<=7000n;p+=2n)if(ordinary(p)){
  let S=closure([p]);if(S&&cmp(fprod(S),Q(2))<0n){pool.push(S);counts.localTrees++}
 }
 let seed=105220261205n;const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>7n)%BigInt(n))};
 function sample(){
  let S=new Map();for(let j=0;j<1+rnd(6);j++){let C=pool[rnd(pool.length)];if([...C.keys()].some(k=>S.has(k)))continue;let M=new Map([...S,...C]);if(cmp(fprod(M),Q(2))<0n)S=M}
  return S;
 }
 for(let j=0;j<1600;j++)compare(sample(),sample());
 // Explicit pairs of genuine prime trees with a shared descendant, to exercise replacement gaps.
 let byLeaf=new Map();
 for(let S of pool){for(let [k,x] of S)if(!x.ch.length){let v=byLeaf.get(k)||[];v.push(S);byLeaf.set(k,v)}}
 const lists=[...byLeaf.values()].filter(a=>a.length>=2);
 for(let j=0;j<1200;j++){let a=lists[rnd(lists.length)];compare(a[rnd(a.length)],a[rnd(a.length)])}
 // Genuine binary source closures in a finite range. Only the binary conditions
 // are imposed; these need not extend to a full exact E solution.
 const hosts=[];
 for(let a=2;a<=38;a++){
  let N=pow(2,a)+1n,R=N,c=0;while(R%5n===0n){R/=5n;c++}
  let roots=factors(R),S=closure(roots);if(!S||cmp(fprod(S),Q(2))>=0n){counts.rejectedSources++;continue}
  const X=c+total(S,"w"),H=total(S,"h"),Y=a-H;
  if(X<1||Y<1||ell(pow(5,X))!==Y){counts.rejectedSources++;continue}
  ck(cmp(mul(add(Q(1),Q(1,pow(2,a))),fprod(S)),Q(pow(5,X),pow(2,Y)))===0n,"binary exact transfer");
  hosts.push({a,S,X,Y,c,roots});counts.localBinarySources++;
 }
 const sourcePairs=[];
 for(let i=0;i<hosts.length;i++)for(let j=i+1;j<hosts.length;j++){
  let x=hosts[i],y=hosts[j];if(x.X!==y.X)continue;
  let r=compare(x.S,y.S),E=pow(2,x.a);
  ck(cmp(r.ratio,div(add(Q(1),Q(1,E)),add(Q(1),Q(1,pow(2,y.a)))))===0n,"exact same-transfer ratio");counts.sameTransferSourcePairs++;
  if(!r.A.A.size||!r.B.A.size)continue;
  counts.incomparableSourcePairs++;let p=r.rows[0].p,M=cutoff(p,3);
  let pA=[...r.A.A.values()].map(x=>x.p).reduce((x,y)=>x<y?x:y),pB=[...r.B.A.values()].map(x=>x.p).reduce((x,y)=>x<y?x:y);
  ck(pA<=M&&pB<=M,"two-sided minimum mismatch");counts.sourceMinChecks++;
  const z=r.rows[0],pure=[...r.A.A.values(),...r.B.A.values()].every(x=>x.w===0&&x.ch.length===1);
  if(pure&&x.a>=6){ck(z.k>0&&E>BigInt(z.k)*p,"pure difference cofactor");counts.pureDifferenceSourcePairs++}
  if(z.k&&E>BigInt(z.k)*p){
   let op=r.rows.filter(t=>t.sign*z.sign<0n);ck(op.length>0,"opposite signed path");
   let V=prod(op.map(t=>t.sign>0n?t.R:div(Q(1),t.R))),eps=div(sub(Q(1,BigInt(z.k)*p),Q(1,E)),add(Q(1),Q(1,E)));
   ck(cmp(sub(V,Q(1)),eps)>0n,"opposed mass");
   const m=op.map(t=>t.p).reduce((x,y)=>x<y?x:y);ck(cmp(mul(Q(2),tail(m-1n)),eps)>0n,"opposite tail");counts.exactCancellationChecks++;
  }
  sourcePairs.push({a:x.a,a2:y.a,X:x.X,pA:String(pA),pB:String(pB),pure,firstType:z.k,oppositeTest:!!(z.k&&E>BigInt(z.k)*p)});
 }
 // Exact arithmetic stress tests of cofactor budgets and constructed opposing
 // product ratios. These do not assert existence of corresponding forests.
 for(let it=0;it<12000;it++){
  let a=6+rnd(120),E=pow(2,a),k=rnd(2)?2:4,C=BigInt(k===2?3:5),p=(E+1n)/C;
  if(it%2)p=3n+BigInt(rnd(3000))%p;if(p<3n)p=3n;
  if(p*C>E+1n)continue;
  ck(BigInt(k)*p<E,"strict threshold");let eps=div(sub(Q(1,BigInt(k)*p),Q(1,E)),add(Q(1),Q(1,E)));
  ck(cmp(eps,Q(1,64n*p))>=0n,"uniform cofactor epsilon");counts.cofactorThresholds++;
  let R=add(Q(1),Q(1,BigInt(k)*p)),r=add(Q(1),Q(1,2n*E)),V=div(R,r);
  ck(cmp(sub(V,Q(1)),eps)>0n&&cmp(div(R,V),Q(1))>0n,"constructed cancellation");counts.constructedCancellationProfiles++;
 }
 const table=[];
 for(let p of [3n,7n,31n,127n,1021n,10007n,1000003n]){let M1=cutoff(p,3),M2=cutoff(p,64);ck(cmp(mul(Q(2),tail(M1)),Q(1,3n*p))<=0n&&cmp(mul(Q(2),tail(M2)),Q(1,64n*p))<=0n,"tail threshold");counts.tailChecks+=2;table.push({p:String(p),twoSidedMinCutoff:String(M1),opposedPureCutoff:String(M2)})}
 return {status:"PASS",counts,hosts:hosts.map(x=>({a:x.a,X:x.X,roots:x.roots.map(String)})),sourcePairs,table,scope:"Exact rational finite regressions on genuine local prime forests, binary-source closures, and abstract cancellation arithmetic. Local binary closures are not asserted to satisfy full E or original H2. Universal theorems have separate proofs."};
}
console.log(JSON.stringify(audit(),null,2));
