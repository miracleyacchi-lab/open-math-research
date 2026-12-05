/* Exact finite regression only: the all-index estimate uses Corvaja--Zannier. */
function audit(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 const pow=(a,n)=>BigInt(a)**BigInt(n);
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const modpow=(a,n,p)=>{let x=(a%p+p)%p,r=1n;for(let k=BigInt(n);k;k>>=1n){if(k&1n)r=r*x%p;x=x*x%p}return r};
 const prime=n=>{if(n<2n)return false;if(n%2n===0n)return n===2n;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n)return false;return true};
 const prod=xs=>xs.reduce((a,b)=>a*b,1n);
 const evalp=(f,x)=>f.slice().reverse().reduce((a,b)=>a*x+b,0n);
 const trim=f=>{while(f.length&&f[f.length-1]===0n)f.pop();return f};
 const mul=(a,b)=>{let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return trim(r)};
 function det(A){
  A=A.map(r=>r.slice());let sign=1n,prev=1n,N=A.length;
  if(N===0)return 1n;
  for(let k=0;k<N-1;k++){
   if(!A[k][k]){let r=k+1;while(r<N&&!A[r][k])r++;if(r===N)return 0n;[A[k],A[r]]=[A[r],A[k]];sign=-sign}
   let p=A[k][k];for(let i=k+1;i<N;i++)for(let j=k+1;j<N;j++){let x=p*A[i][j]-A[i][k]*A[k][j];check(x%prev===0n,"Bareiss exact");A[i][j]=x/prev}
   for(let i=k+1;i<N;i++)A[i][k]=0n;prev=p;
  }return sign*A[N-1][N-1]
 }
 // For monic P, resultant(P,X^k-1) is the determinant of multiplication
 // by X^k-1 in the quotient ring. Independent of evaluation exponent h.
 function resultant(f,k){
  const d=f.length-1;check(f[d]===1n,"monic");const mat=Array.from({length:d},()=>Array(d).fill(0n));
  for(let col=0;col<d;col++){
   let a=Array(d).fill(0n);a[col]=1n;
   for(let t=0;t<k;t++){let z=a[d-1];a=[0n,...a.slice(0,-1)];for(let j=0;j<d;j++)a[j]-=z*f[j]}
   a[col]-=1n;for(let row=0;row<d;row++)mat[row][col]=a[row]
  }return det(mat)
 }
 const counts={dependent_cases:0,dependent_admitted:0,dependent_even_exponents:0,polynomial_values:0,prime_value_cases:0,source_hits:0,aggregate_divisibility:0,resultants:0,synthetic_trees:0,polynomial_encodings:0,positive_root_brackets:0,budget_bounds:0,denominator_clearings:0};
 let fixtures=[];
 // Primitive binomials X^d-beta^s (including s negative, and s=0).
 // We deliberately allow reducible binomials here; the dependent bound needs
 // only the resulting integer identity.
 for(let b of [2,5])for(let d=1;d<=4;d++)for(let s=-4;s<=4;s++)for(let h=0;h<=5;h++){
  const v=pow(b,Math.max(0,-s)+d*h)-pow(b,Math.max(0,s));if(v<=1n||v>10000000000n)continue;
  for(let c=1;c<=20;c++){if(v%BigInt(c))continue;const p=v/BigInt(c);if(p===2n||p===5n||!prime(p))continue;
   counts.dependent_cases++;
   for(let n=1;n<=24;n++){if(modpow(BigInt(b),n,p)!==p-1n)continue;const t=d*h-s;check(t>0&&t%2===0,"even order");counts.dependent_even_exponents++;const vv=pow(b,t)-1n;
    check(vv%p===0n&&vv/p<=BigInt(c),"bounded remaining cofactor");check(pow(b,t/2)-1n<=BigInt(c),"factor split");check(p<BigInt(c+1)**2n,"bounded dependent prime");counts.dependent_admitted++;
   }
  }
 }
 // All are monic with P(0)<0, hence positive real root. Some are reducible
 // or dependent; this arithmetic check asserts only common resultant divisibility.
 const polys=[[-3n,1n],[-2n,1n],[-1n,1n],[-3n,0n,1n],[-1n,-1n,1n],[-2n,1n,1n],[-3n,2n,1n],[-2n,0n,0n,1n],[-5n,1n,0n,1n],[-7n,0n,-1n,1n]];
 for(let b of [2,5])for(let i=0;i<polys.length;i++){
  const f=polys[i],ps=new Set();
  for(let h=0;h<=8;h++){let v=evalp(f,pow(b,h));counts.polynomial_values++;if(v<=1n||v>1000000000000n)continue;
   for(let c=1;c<=12;c++)if(v%BigInt(c)===0n){let p=v/BigInt(c);if(p!==2n&&p!==5n&&prime(p)){ps.add(p);counts.prime_value_cases++}}
  }
  for(let n=1;n<=32;n++){
   const res=resultant(f,2*n);counts.resultants++;let hits=[...ps].filter(p=>modpow(BigInt(b),n,p)===p-1n);counts.source_hits+=hits.length;
   for(let p of hits)check(res%p===0n,"resultant divisibility");
   check(gcd(pow(b,n)+1n,res)%prod(hits)===0n,"aggregate prime product divides gcd");counts.aggregate_divisibility++;
   if(hits.length>1&&fixtures.length<15)fixtures.push({b,i,n,hits:hits.map(String)})
  }
 }
 // Exact bounded-template encodings: signed offsets, arbitrary finite shape,
 // and a single positive scale independently chosen in each tree.
 let seed=1052;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const flatten=t=>[t,...t.ch.flatMap(flatten)];
 for(let i=0;i<500;i++){
  const b=i%2?2:5,g=7-b,H=2+rand(7);
  function gen(depth=0){
   let j=rand(4),delta=rand(7)-3;
   if(j*H+delta<0)delta=-j*H;
   let h=j*H+delta,w=rand(4);
   if(b===2&&h===0){delta++;h++}
   if(b===5&&w===0)w=1;
   return {j,delta,h,w,ch:Array.from({length:depth<2?rand(3):0},()=>gen(depth+1))}
  }
  const t=gen(),vs=flatten(t),B=vs.reduce((a,v)=>a+Math.abs(v.delta)+v.w,0),J=vs.reduce((a,v)=>a+v.j,0);
  function rec(v){
   let P=Array(v.j+1).fill(0n);P[v.j]=pow(b,Math.max(v.delta,0))*pow(g,v.w);let E=Math.max(0,-v.delta),p=pow(b,v.h)*pow(g,v.w);
   for(const c of v.ch){const u=rec(c);E+=u.E;P=mul(P,u.P);p*=u.p}
   P[0]-=pow(b,E);return {P:trim(P),E,p:p-1n}
  }
  const z=rec(t);check(z.p>=1n,"positive label");counts.synthetic_trees++;
  check(evalp(z.P,pow(b,H))===pow(b,z.E)*z.p,"exact encoding");counts.polynomial_encodings++;
  check(vs.length<=B+J&&z.E<=B&&z.P.length-1===J&&z.P.reduce((a,c)=>a+abs(c),0n)<=pow(2,B+J)*pow(5,B),"template budget");counts.budget_bounds++;counts.denominator_clearings+=Number(z.E>0);
  if(J>0){
   // All constant descendant subtrees evaluate positively; locate a deepest
   // positive mark and verify the sign condition at the two endpoints.
   const anymark=v=>v.j>0||v.ch.some(anymark);
   const deep=v=>v.ch.some(anymark)?deep(v.ch.find(anymark)):v;
   const u=rec(deep(t));check(u.P[0]<0n&&evalp(u.P,pow(b,H))>0n,"positive root bracket");counts.positive_root_brackets++;
  }
 }
 return {counts,fixtures}
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({...a,replayEqual:true},null,2));
