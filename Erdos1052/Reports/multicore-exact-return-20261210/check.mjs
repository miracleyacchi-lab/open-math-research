function audit(){
 const c={};const inc=k=>c[k]=(c[k]??0)+1;const assert=(x,m)=>{if(!x)throw Error(m)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const prod=a=>a.reduce((x,y)=>x*y,1n);
 const pow=(a,b)=>a**BigInt(b);
 const mod=(a,m)=>(a%m+m)%m;
 const powmod=(a,e,m)=>{let t=1n;while(e){if(e&1n)t=t*a%m;a=a*a%m;e>>=1n}return t};
 const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
 const factors=n=>{const a=[];for(let p=2;p*p<=n;p++){if(n%p===0){a.push(p);while(n%p===0)n/=p;}}if(n>1)a.push(n);return a};
 const odd=n=>{while(n%2===0)n/=2;return n};
 const val=(n,p)=>{let a=0;while(n%p===0n){n/=p;a++}return a};
 const prim2=p=>prime(p)&&factors(p-1).every(q=>powmod(2n,BigInt((p-1)/q),BigInt(p))!==1n);
 for(const base of [2n,3n,5n,7n,11n]){
  for(let m=1;m<=30;m++){
   const M=pow(base,m)+1n,T=pow(base,m-1);
   for(let k=0;k<=6*m;k++){
    const d=mod(-powmod(base,BigInt(k),M),M);
    if(d>0n&&gcd(d,base)===1n&&d<T){assert(d===1n&&k%(2*m)===m,"core residue");inc("small_core_residues");}
    inc("core_residues");
   }
  }
  for(let N=3;N<=80;N++){
   const qs=factors(odd(N));if(qs.length<2)continue;
   const m1=N/qs[0],m2=N/qs[1],A=pow(base,m1)+1n,B=pow(base,m2)+1n,M=lcm(A,B),T=pow(base,m2-1);
   assert(lcm(BigInt(m1),BigInt(m2))===BigInt(N),"lcm exponent");
   for(let k=1;k<N;k++){
    const d=mod(-powmod(base,BigInt(k),M),M);
    if(d>0n&&gcd(d,base)===1n)assert(d>=T,"two complete cores");
    inc("two_core_residues");
   }
  }
 }
 const ps=Array.from({length:998},(_,i)=>i+3).filter(prim2);
 const L=ps.reduce((v,p)=>lcm(v,BigInt(odd(p-1))),1n);
 assert(ps.length===67&&L===236195464176610123863441150238874519547552454284203835283957311675n,"primitive certificate");
 for(let q=5;q<=1000;q+=2){
  if(!prime(q))continue;
  let Lq=L;while(Lq%BigInt(q)===0n)Lq/=BigInt(q);
  assert(BigInt(q-1)%Lq!==0n,"small q eliminated");
  inc("small_q_primes");
 }
 for(const b of [4,8,16,32,64]){
  for(const q of [5,7,11,13,17,19,23,29,31]){
   for(const j of [0,1]){
    const m=b*q**j,X=pow(2n,m),C=X+1n,P=(pow(X,q-2)+1n)/C,R=(pow(X,q)+1n)/C;
    const D=pow(2n,2*m)*P-R;
    assert(D===X-1n,"gap two intercept");inc("gap_two_intercepts");
    for(let t=1;t<b;t++){
     const v=pow(2n,m-t)-1n;
     assert(gcd(P,v)===1n,"forced pure suffix");
     assert((R-1n)%pow(2n,t)===0n,"root division");
     inc("pure_suffix_steps");
    }
    for(const ell of ps.filter(p=>p<=b)){
     const E=BigInt(ell);
     if((R-1n)%E!==0n){
      const hits=Array.from({length:ell-1},(_,i)=>i).filter(i=>mod(powmod(2n,BigInt(i),E)+(R-1n),E)===0n);
      assert(hits.length===1&&hits[0]<b,"primitive return");inc("modular_obstructions");
     }else{let D=BigInt(odd(ell-1));while(D%BigInt(q)===0n)D/=BigInt(q);assert(BigInt(q-1)%D===0n,"odd part constraint");inc("modular_survivors");}
     if(b>=16&&((q===5&&ell===13)||(q===7&&ell===11)))assert((R-1n)%E!==0n,"small gap-two prime");
    }
   }
  }
 }
 for(const beta of [3n,5n,7n,11n,13n,17n,19n])for(let N=2;N<=60;N++)for(let k=1;k<N;k++){
  const delta=val(pow(beta,k)+1n,2n)-val(pow(beta,N)+1n,2n);
  if(delta>0)assert(k%2===1&&N%2===0&&beta%4n===3n,"odd source parity");
  if(beta%4n===1n)assert(delta===0,"one mod four");
  inc("odd_source_valuation_profiles");
 }
 const known=[[[2n,1],[3n,1]],[[2n,2],[3n,1],[5n,1]],[[2n,1],[3n,2],[5n,1]],[[2n,6],[3n,1],[5n,1],[7n,1],[13n,1]],[[2n,18],[3n,1],[5n,4],[7n,1],[11n,1],[13n,1],[19n,1],[37n,1],[79n,1],[109n,1],[157n,1],[313n,1]]];
 for(const fs of known){
  assert(prod(fs.map(([p,e])=>pow(p,e)+1n))===2n*prod(fs.map(([p,e])=>pow(p,e))),"UPN fixture");
  const P=fs.filter(([p,e])=>p!==2n&&e===1).map(([p])=>p);
  const S=fs.filter(([p,e])=>p===2n||e>1);
  const parent=new Map(P.map(p=>{const a=fs.filter(([q,e])=>(pow(q,e)+1n)%p===0n);assert(a.length===1,"supplier");return [p,a[0][0]];}));
  const path=p=>{let a=[];while(parent.has(p)){p=parent.get(p);a.push(p);}return a;};
  for(const [beta,N] of S){
   const A=pow(beta,N)+1n,D=P.filter(p=>path(p).at(-1)===beta);
   for(let mask=0;mask<2**D.length;mask++){
    const T=new Set(D.filter((_,i)=>(mask>>i)&1)),V=D.filter(p=>!T.has(p));
    if(V.some(p=>path(p).some(q=>T.has(q))))continue;
    const H=V.reduce((a,p)=>a+val(p+1n,beta),0),k=N-H;
    if(k<0)continue;
    const num=A*prod(V.map(p=>p+1n)),den=pow(beta,H)*prod(V);
    assert(num%den===0n,"actual integer prefix");const Q=num/den,d=Q-pow(beta,k);
    assert(d>0n,"actual positive defect");inc("actual_prefixes");
    if(!V.length)continue;
    if(beta!==2n){
     assert(val(Q,2n)===val(A,2n)+V.reduce((a,p)=>a+val(p+1n,2n),0),"actual odd source charge");
     if(beta%4n===1n)assert(d!==1n,"actual odd source exact exclusion");
     inc("actual_odd_proper_prefixes");
    }
    for(const q of factors(odd(N))){
     const m=N/q,C=pow(beta,m)+1n;
     const root=p=>{const a=path(p);return a.length===1?p:a[a.length-2];};
     const remaining=V.filter(p=>C%root(p)===0n);
     if(!remaining.length){assert(Q%C===0n,"complete packet");inc("actual_completed_packets");}
     if(beta!==2n){
      const threshold=pow(beta,m-1);
      assert(d>=threshold||4n*d*d>pow(beta,k),"actual odd packet bound");
      inc("actual_odd_packet_bounds");
     }
    }
   }
  }
 }
 return Object.fromEntries(Object.entries(c).sort(([a],[b])=>a.localeCompare(b)));
}
console.log(JSON.stringify(audit()));
