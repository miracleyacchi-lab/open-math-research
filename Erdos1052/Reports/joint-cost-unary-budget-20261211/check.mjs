function verify(){
 const A=(x,m)=>{if(!x)throw Error(m)},bi=BigInt;
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};
 const F=(a,b=1n)=>{A(b>0n,"denominator");const g=gcd(a,b);return[a/g,b/g]};
 const plus=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const times=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 const sum=xs=>xs.reduce(plus,F(0n)),prod=xs=>xs.reduce(times,F(1n)),ip=xs=>xs.reduce((a,b)=>a*b,1n);
 const fact=n=>ip(Array.from({length:n},(_,i)=>bi(i+1)));
 const pow=(a,n)=>F(a[0]**bi(n),a[1]**bi(n));
 const min=(a,b)=>le(a,b)?a:b;
 const comb=(xs,k)=>{let out=[];function rec(i,v){if(v.length===k){out.push(v);return}for(let t=i;t<=xs.length-(k-v.length);t++)rec(t+1,v.concat(xs[t]));}rec(0,[]);return out};
 const factor=n=>{let f=new Map();for(let p=2;p*p<=n;p++)while(n%p===0){n/=p;f.set(p,(f.get(p)||0)+1)}if(n>1)f.set(n,1);return f};
 const prime=n=>n>=2&&factor(n).size===1&&factor(n).get(n)===1;
 const Q=I=>ip(I.map(bi)),W=I=>F(1n,ip(I.map(q=>bi(q-1))));
 const key=I=>I.join(",");
 let c={actualUPNs:0,actualValuationRows:0,actualJointCapacities:0,hybridProfiles:0,hierarchyBlocks:0,hierarchySums:0,localPrimeLeaves:0,lightMatchingLeaves:0,lightIncidences:0,heavyCoreLeaves:0,weightedCoreControls:0,scaleRemovals:0,actualBinaryUnaryRoots:0,affinePaths:0,divisorHits:0,primePathDivisorHits:0,integerEnvelope:0,aggregateBudgetControls:0};
 function caps(rows,I,d){const z=Q(I)**bi(d);return rows.filter(s=>s.x+1n>=z&&I.every(q=>s.u.includes(q))).length;}
 function info(rows,qs,j,k,d,B){
   const edges=comb(qs.filter(q=>q>B),j);
   const M=new Map();
   for(const I of edges){
     const q=Q(I),w=W(I),N=caps(rows,I,d),v=F(bi(N),q**bi(k));
     M.set(key(I),{I,q,w,N,v,cost:min(w,v),light:le(v,w)});
   }
   return {M,C:sum([...M.values()].map(z=>z.cost))};
 }
 function audit(rows,qs){
  for(const d of [1,2,3])for(const k of [1,2,3])for(const B0 of [2,5]){
   const cache=new Map();
   for(let j=1;j<=qs.length;j++)cache.set(j,info(rows,qs,j,k,d,B0));
   const active=qs.filter(q=>q>B0);
   for(let j=1;j<=3;j++)for(let r=2;j*r<=active.length&&r<=4;r++){
    const small=cache.get(j),big=cache.get(j*r);
    A(le(big.C,times(pow(small.C,r),F(1n,fact(r)))),"hierarchy total");c.hierarchySums++;
    let chosen=new Set();
    for(const x of big.M.values()){
     const parts=Array.from({length:r},(_,i)=>x.I.slice(i*j,(i+1)*j));
     const blocks=parts.map(I=>small.M.get(key(I)));
     A(blocks.every(z=>x.N<=z.N),"incidence monotonicity");
     A(le(x.cost,prod(blocks.map(z=>z.cost))),"hierarchy pointwise");
     const id=parts.map(key).join("|");A(!chosen.has(id),"partition injection");chosen.add(id);c.hierarchyBlocks++;
    }
   }
   for(let j=1;j<=Math.min(3,active.length);j++){
    const r=k+1,base=cache.get(j),heavy=[...base.M.values()].filter(z=>!z.light),T=sum(heavy.map(z=>z.w)),L=sum([...base.M.values()].filter(z=>z.light).map(z=>z.v));
    A(eq(plus(T,L),base.C),"minimum partition");
    for(const B of [Math.max(B0,3),Math.max(B0,11)]){
     let mass=F(0n),inc=new Map(),cores=new Map();
     for(const s of rows){
      const eligible=s.u.filter(q=>q>B&&bi(q)**bi(j*d)<=s.x+1n);
      A(s.u.length-eligible.length<=B+j*d-1,"scale removal");c.scaleRemovals++;
      const tuples=comb(eligible,j);
      const light=tuples.map(I=>base.M.get(key(I))).filter(z=>z.light);
      const match=[],taken=new Set();
      for(const e of light)if(e.I.every(q=>!taken.has(q))){match.push(e);e.I.forEach(q=>taken.add(q));if(match.length===r)break;}
      if(match.length===r){
       const p=ip(match.map(e=>e.q)),rhs=sum(match.map(e=>F(1n,bi(r)*e.q**bi(r))));
       A(s.x-1n>=p&&le(F(1n,p),rhs),"AMGM");
       mass=plus(mass,F(1n,s.x-1n));c.lightMatchingLeaves++;
       for(const e of match){A(s.x+1n>=e.q**bi(d),"far scale");const id=key(e.I);inc.set(id,(inc.get(id)||0)+1);c.lightIncidences++}
      }else{
       const rest=eligible.filter(q=>!taken.has(q));
       A(comb(rest,j).every(I=>!base.M.get(key(I)).light),"heavy clique");
       const ell=Math.floor(rest.length/j),core=rest.slice(0,ell*j);
       const K=B+j*d-1+j*(r-1)+j-1;
       A(s.u.length-core.length<=K,"bounded remainder");
       if(ell){const parts=Array.from({length:ell},(_,i)=>core.slice(i*j,(i+1)*j));A(parts.every(I=>!base.M.get(key(I)).light),"heavy block partition");A(eq(W(core),prod(parts.map(W))),"core weight");
        if(!cores.has(ell))cores.set(ell,new Map());cores.get(ell).set(key(core),W(core));c.heavyCoreLeaves++;}
      }
     }
     let bound=F(0n);
     for(const [id,n] of inc){const e=base.M.get(id);A(n<=e.N,"actual incidence cap");bound=plus(bound,F(bi(e.N),bi(r)*e.q**bi(r)));}
     A(le(mass,bound)&&le(bound,times(L,F(1n,bi(r)*bi(B)**bi(j)))),"light mass bound");
     for(const [ell,M] of cores){A(le(sum([...M.values()]),times(pow(T,ell),F(1n,fact(ell)))),"factorial core mass");c.weightedCoreControls++;}
     c.hybridProfiles++;
    }
   }
  }
 }
 const known=[
  {2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},
  {2:6,3:1,5:1,7:1,13:1},
  {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}
 ];
 const knownBinary=[];
 for(const es of known){
  const ps=Object.keys(es).map(Number).sort((a,b)=>a-b),comp=new Map(ps.map(p=>[p,p**es[p]])),fs=new Map(ps.map(p=>[p,factor(comp.get(p)+1)]));
  A(ip([...comp.values()].map(x=>bi(x+1)))===2n*ip([...comp.values()].map(bi)),"UPN balance");
  for(const q of ps){A(ps.reduce((n,p)=>n+(fs.get(p).get(q)||0),0)===es[q]+(q===2?1:0),"valuation");c.actualValuationRows++;}
  const S=ps.filter(q=>q!==2&&ps.filter(p=>fs.get(p).has(q)).length>=2),U=ps.filter(q=>q!==2&&!S.includes(q));
  const rows=U.filter(p=>es[p]===1&&U.every(q=>!fs.get(p).has(q))).map(p=>({x:bi(p),u:S.filter(q=>fs.get(p).get(q)===1)}));
  for(let j=1;j<=S.length;j++)for(const I of comb(S,j))for(const d of [1,2,3]){
   A(caps(rows,I,d)<=Math.min(...I.map(q=>es[q])),"actual e cap");c.actualJointCapacities++;}
  audit(rows,S);
  if(ps.every(p=>p===2||p===5||es[p]===1)&&es[5]){
   for(const p of fs.get(2).keys())if(p!==5&&p!==2){
    const list=[];let q=p,ok=true;
    while(true){if(q===5||q===2||es[q]!==1){ok=false;break}
     list.push(q);const kids=[...fs.get(q)].filter(([z])=>z!==2&&z!==5);
     if(kids.length===0)break;if(kids.length!==1||kids[0][1]!==1){ok=false;break}q=kids[0][0];}
    if(ok){list.reverse();const leaf=fs.get(list[0]),h=leaf.get(2)||0,w=leaf.get(5)||0,word=list.slice(1).map(z=>[fs.get(z).get(2)||0,fs.get(z).get(5)||0]);knownBinary.push({h,w,word,a:es[2],p});}
   }
  }
  c.actualUPNs++;
 }
 const qs=[3,5,7,11,13,17,19,23],relaxed=[];
 for(let mask=0;mask<256;mask++){
  const u=qs.filter((q,i)=>mask&(1<<i)),left=qs.filter((q,i)=>!(mask&(1<<i)));
  for(let h=1;h<=3;h++){
   const v=h===3&&left.length?bi(left[0])**2n:1n,x=2n**bi(h)*Q(u)*v-1n;if(x>=3n)relaxed.push({x,u});
  }
 }
 A(new Set(relaxed.map(s=>s.x.toString())).size===relaxed.length,"unique labels");
 const local=relaxed.filter(s=>s.x<2000000n&&!qs.includes(Number(s.x))&&prime(Number(s.x)));c.localPrimeLeaves=local.length;
 let seed=1052;const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 for(const rows of [local,...Array.from({length:5},()=>relaxed.filter(()=>next()%8===0))])audit(rows,qs);
 // Affine path divisor test. For large labels primality is not claimed.
 function path(h,w,word,knownA,knownP){
  const leaf=2n**bi(h)*5n**bi(w)-1n;if(leaf<3n)return;
  let M=1n,b=0n,H=0,W0=0,r0=leaf,primePath=leaf<=2000000n&&prime(Number(leaf));
  for(const [g,v] of word){const m=2n**bi(g)*5n**bi(v);M*=m;b=m*b+1n;H+=g;W0+=v;r0=m*r0-1n;primePath=primePath&&r0<=2000000n&&prime(Number(r0));}
  const D=M+b,A0=5n**bi(w+W0),k=h+H,L=H+3*(w+W0)+2,E=A0>D?A0:D;
  A(b<M&&D<2n*M&&r0===A0*2n**bi(k)-D,"affine expansion");
  A(r0>2n**bi(k-1)&&E<=2n**bi(L),"size and cost");
  if(w===0&&leaf<=2000000n&&prime(Number(leaf)))A(prime(h),"Mersenne exponent");
  c.affinePaths++;
  if(knownA!==undefined){A(r0===bi(knownP),"actual path endpoint");c.actualBinaryUnaryRoots++;}
  let z=1n;
  for(let a=1;a<=(knownA===undefined?160:knownA);a++){
   z=z*2n%r0;if((z+1n)%r0)continue;
   const u=Math.floor(a/k),v=a%k,num=D**bi(u)*2n**bi(v)+A0**bi(u);
   A(num%r0===0n,"reduced congruence");
   const m=num/r0;A(m<=E**bi(u),"quotient bound");
   A((A0**bi(u)+m*D)%2n**bi(v)===0n,"binary residue");
   A(r0<=3n*E**bi(2*u+1),"divisor cap");
   if(k>L+3)A(bi(k-L-3)**2n<=2n*bi(a*L),"square root bound");
   const upper=4*L+2*Math.ceil(Math.sqrt(a*L));
   A(r0<=2n**bi(upper),"integer log envelope");
   c.divisorHits++;c.integerEnvelope++;if(primePath)c.primePathDivisorHits++;
  }
 }
 const alphabet=[[1,0],[2,0],[3,0],[1,1],[2,1],[1,2]];
 const words=[[],...alphabet.map(x=>[x]),...alphabet.flatMap(x=>alphabet.map(y=>[x,y]))];
 for(let h=1;h<=12;h++)for(let w=0;w<=2;w++)for(const wd of words)path(h,w,wd);
 for(const z of knownBinary)path(z.h,z.w,z.word,z.a,z.p);
 // Verify the aggregate Cauchy and high-cost inequalities without relying
 // on approximate logarithms: ceil sqrt bounds via exact integer arithmetic.
 function isqrt(n){let x=n,y=(x+1n)/2n;if(n<2n)return n;while(y<x){x=y;y=(x+n/x)/2n}return x}
 for(let t=0;t<800;t++){
  const ls=Array.from({length:1+next()%30},()=>2+next()%1000),C=ls.reduce((s,x)=>s+x,0),M=ls.length,T=2+next()%100;
  // Use pairwise AM-GM squared (sqrt l_i*l_j <= (l_i+l_j)/2).
  let rhs=0;for(const l of ls)for(const m of ls){A(4n*bi(l*m)<=bi(l+m)**2n,"Cauchy term");rhs+=l+m;}
  A(rhs===2*M*C,"Cauchy aggregation");
  for(const l of ls.filter(l=>l>T))A(bi(T*l)<=bi(l)**2n,"large cost");
  const a=64+next()%10000,K=isqrt(bi(a*T));A(K*K<=bi(a*T)&&(K+1n)**2n>bi(a*T),"exact sqrt");
  c.aggregateBudgetControls++;
 }
 return c;
}
console.log(JSON.stringify(verify()));
