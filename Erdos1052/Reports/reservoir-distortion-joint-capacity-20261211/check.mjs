function verify(){
 const A=(b,m)=>{if(!b)throw Error(m)},bi=n=>BigInt(n);
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a};
 const F=(a,b=1n)=>{const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a);
 const sum=xs=>xs.reduce(add,F(0n)),prod=xs=>xs.reduce(mul,F(1n)),ip=xs=>xs.reduce((a,b)=>a*b,1n);
 const fac=n=>{let f=new Map();for(let p=2;p*p<=n;p++)while(n%p===0){n/=p;f.set(p,(f.get(p)||0)+1)}if(n>1)f.set(n,1);return f};
 const prime=n=>n>=2&&fac(n).size===1&&fac(n).get(n)===1;
 const ds=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
 const mu=n=>{let f=fac(n);return [...f.values()].some(e=>e>1)?0:f.size%2?-1:1};
 const cyc=(beta,b,d)=>{let f=F(1n);for(const z of ds(d)){const a=bi(beta)**bi(b*z)+1n;let m=mu(d/z);if(m)f=mul(f,m===1?F(a):F(1n,a))}A(f[1]===1n,"cyclotomic");return f[0]};
 const abund=xs=>prod(xs.map(x=>F(bi(x+1),bi(x))));
 const tree=(p)=>{let f=fac(p+1),cs=[...f].filter(([q])=>q!==2&&q!==5);if(!prime(p)||p===2||p===5||cs.some(([q,e])=>e!==1))return null;let v=[p],l=cs.length?[]:[p];for(const [q]of cs){let t=tree(q);if(!t||t.v.some(x=>v.includes(x)))return null;v.push(...t.v);l.push(...t.l)}return{p,v,l,min:Math.min(...l)}};
 const ceilPow=(p,l)=>{let d=1;while(bi(l)**bi(d)<bi(p))d++;return d};
 let packets=0,partitions=0,treeTail=0,steps=0,crossings=0,armCases=0,primeArmCases=0,fermat=0,depthBands=0,profiles=0,matches=0,cliques=0,incidence=0;
 function check(T,Q,pow,c,nu,gamma){
  const v=T.flatMap(t=>t.v),F0=abund(v),V=mul(F0,F(pow+1n,pow)),D=V[1],U=64n*bi(c+1)*D;
  A(Q===bi(gamma)**bi(nu)*ip(T.map(t=>bi(t.p))),"root product");
  for(let mask=0;mask<2**T.length;mask++){
   const core=T.filter((_,i)=>mask&(1<<i)),other=T.filter((_,i)=>!(mask&(1<<i))).sort((x,y)=>x.min-y.min);
   let P=ip(core.map(t=>bi(t.p))),P0=P,Fcur=abund(core.flatMap(t=>t.v)),expo=1n;
   const Ds=other.map(t=>ceilPow(t.p,t.min)),exAll=ip(Ds.map(d=>bi(1+d)));
   for(let i=0;i<other.length;i++){
    const t=other[i],ell=t.min,tail=other.slice(i).flatMap(z=>z.v);
    A(P%Fcur[1]===0n,"denominator divides frontier");
    A(le(F(1n,D*P),sub(V,Fcur)),"strict gap");
    A(le(sum(tail.map(p=>F(1n,bi(p)))),F(8n*bi(c+1),bi(ell+1))),"smooth tail");treeTail++;
    if(4n*D*P>pow){A(Q<U*P,"crossing");crossings++;break}
    A(bi(ell+1)<=32n*bi(c+1)*D*P,"leaf gap");
    const d=Ds[i];A(U*P*bi(t.p)<=(U*P)**bi(1+d),"distortion recurrence");
    P*=bi(t.p);Fcur=mul(Fcur,abund(t.v));expo*=bi(1+d);
    A(U*P<=(U*P0)**expo,"prefix induction");steps++;
   }
   A(Q<=bi(gamma)**bi(nu)*(U*P0)**exAll,"reservoir inequality");partitions++;
  }
 }
 for(const [a,e,P] of [[2,1,[3]],[6,1,[3,7,13]],[18,4,[3,7,11,13,19,37,79,109,157,313]]]){
  A((2n**bi(a)+1n)*(5n**bi(e)+1n)*ip(P.map(p=>bi(p+1)))===2n**bi(a+1)*5n**bi(e)*ip(P.map(bi)),"UPN");
  const seen=new Set();
  for(const [beta,gamma,n] of [[2,5,a],[5,2,e]]){
   let b=n&-n;for(const d of ds(n/b)){
    const Q=cyc(beta,b,d),f=fac(Number(Q)),T=[...f.keys()].filter(p=>p!==2&&p!==5).map(tree);
    A(T.every(t=>t!==null),"actual tree");
    for(const x of T.flatMap(t=>t.v)){A(!seen.has(x)&&P.includes(x),"unique");seen.add(x)}
    const nu=f.get(gamma)||0,c=nu+T.flatMap(t=>t.v).reduce((s,p)=>s+(fac(p+1).get(gamma)||0),0);
    check(T,Q,bi(beta)**bi(b*d),c,nu,gamma);packets++;
   }
  }
  A(seen.size===P.length,"closure");
 }
 // Divisor estimate: all integer arm candidates; genuine prime arms counted separately.
 for(let h=2;h<=13;h++)for(let t=0;t<=12;t++){
  const k=h+t,s=t+1,D=2n**bi(s)-1n,q=2n**bi(k)-D;
  let good=prime(h);for(let j=0;j<=t&&good;j++)good=prime(Number(2n**bi(h+j)-2n**bi(j+1)+1n));
  let residue=1n;
  for(let a=1;a<=240;a++){
   residue=residue*2n%q;if((residue+1n)%q)continue;
   let u=Math.floor(a/k),v=a%k,w=D**bi(u)*2n**bi(v)+1n;
   A(w%q===0n,"reduced source");const M=w/q;
   A(M<=D**bi(u),"cofactor");A((M*D+1n)%2n**bi(v)===0n,"divisibility");
   A(q<=3n*D**bi(2*u+1),"size bound");
   if(k>s+3)A((k-s-3)**2<=2*a*s,"sqrt bound");
   armCases++;if(good)primeArmCases++;
  }
 }
 for(let h=2;h<=1025;h++){const b=(h-1)&-(h-1),f=2n**bi(b)+1n;for(const t of [2*b-2,4*b-2]){A((2n**bi(h+t)-2n**bi(t+1)+1n)%f===0n,"Fermat collisions");fermat++}}
 for(let a=64;a<=100000;a*=2)for(let j=0;2**j<=Math.sqrt(a);j++){
  const K2=25*a*2**j,M=j>=2?2**(j-1):1;
  A(K2>=M*M,"BT domain");A(K2*K2>=a*M**4,"BT log quarter");
  A((2**(j+1)+3)**2<=9*a*2**j,"band envelope");depthBands++;
 }
 // Joint-capacity hypergraphs: exact finite relaxed labels, and actual local prime leaves.
 const comb=(arr,j)=>{let out=[];function rec(i,c){if(c.length===j){out.push(c);return}for(let k=i;k<=arr.length-(j-c.length);k++)rec(k+1,c.concat(arr[k]))}rec(0,[]);return out};
 const qs=[3,5,7,11,13,17,19],all=[];
 for(let mask=1;mask<128;mask++){let v=qs.filter((_,i)=>mask&(1<<i));for(let h=1;h<=3;h++){const n=Number(ip(v.map(bi))*2n**bi(h)-1n);all.push({n,v})}}
 A(new Set(all.map(x=>x.n)).size===all.length,"labels distinct");
 let seed=1052;const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 const pools=[all.filter(x=>!qs.includes(x.n)&&prime(x.n)),...Array.from({length:10},()=>all.filter(()=>next()%7===0))];
 for(const L of pools)for(let j=1;j<=3;j++)for(let d=1;d<=2;d++){
  const cap=new Map(),key=I=>I.join(","),Q=I=>ip(I.map(bi));
  for(const s of L)for(const I of comb(s.v,j))if(bi(s.n+1)>=Q(I)**bi(d))cap.set(key(I),(cap.get(key(I))||0)+1);
  for(const B of [2,5,11])for(const eta of [0,1])for(const threshold of [1,3]){
   const r=eta+2,light=I=>bi(cap.get(key(I))||0)<=bi(threshold)*Q(I)**bi(eta);
   let lhs=F(0n),rhs=F(0n),used=new Map();
   for(const s of L){
    const eligible=s.v.filter(q=>q>B&&bi(q)**bi(j*d)<=bi(s.n+1));
    A(s.v.filter(q=>q>B).length-eligible.length<=j*d-1,"scale removal");
    const edges=comb(eligible,j).filter(light),matched=[],taken=new Set();
    for(const I of edges)if(I.every(q=>!taken.has(q))){matched.push(I);I.forEach(q=>taken.add(q));if(matched.length===r)break}
    if(matched.length===r){
     const P=ip(matched.map(Q)),am=sum(matched.map(I=>F(1n,bi(r)*Q(I)**bi(r))));
     A(bi(s.n-1)>=P&&le(F(1n,P),am),"tuple AMGM");
     lhs=add(lhs,F(1n,bi(s.n-1)));rhs=add(rhs,am);for(const I of matched){const k=key(I);used.set(k,(used.get(k)||0)+1);incidence++}matches++;
    }else{
     const rest=eligible.filter(q=>!taken.has(q));
     A(rest.length>=eligible.length-j*(r-1),"matching cover");
     A(comb(rest,j).every(I=>!light(I)),"heavy clique");if(rest.length>=j)cliques++;
    }
   }
   let capR=F(0n);for(const [k,n]of used){let I=k.split(",").map(Number);A(n<=(cap.get(k)||0),"joint capacity");capR=add(capR,F(bi(cap.get(k)||0),bi(r)*Q(I)**bi(r)))}
   let fact=1n;for(let i=1;i<=j;i++)fact*=bi(i);
   A(le(lhs,rhs)&&le(rhs,capR)&&le(capR,F(bi(threshold),bi(r)*fact*bi(B)**bi(j))),"global matching mass");profiles++;
  }
 }
 return{actualPackets:packets,reservoirSubsets:partitions,tailChecks:treeTail,recurrenceSteps:steps,crossingChecks:crossings,divisorControls:armCases,genuinePrimeArmControls:primeArmCases,fermatCongruences:fermat,depthBandControls:depthBands,jointProfiles:profiles,lightMatches:matches,heavyCliqueControls:cliques,tupleIncidences:incidence,localPrimeLeaves:pools[0].length};
}
console.log(JSON.stringify(verify()));
