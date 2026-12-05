/* Independent Newton-identity resultant verification; finite checks only. */
function independent(){
 const chk=(x,m)=>{if(!x)throw Error(m)};
 const power=(b,n)=>BigInt(b)**BigInt(n);
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const prime=p=>{if(p<2n)return false;for(let q=2n;q*q<=p;q=q===2n?3n:q+2n)if(p%q===0n)return false;return true};
 const modpow=(b,n,p)=>{let v=1n;for(let i=0;i<n;i++)v=v*BigInt(b)%p;return v};
 // Resultant via Newton identities applied to the k-th powers of roots,
 // not a quotient-ring matrix or Bareiss elimination.
 function resultant(f,k){
   const d=f.length-1;chk(f[d]===1n,"monic");let s=[BigInt(d)];
   for(let i=1;i<=d*k;i++){
     let z=0n;
     if(i<=d){for(let j=1;j<i;j++)z+=f[d-j]*s[i-j];z+=BigInt(i)*f[d-i]}
     else for(let j=1;j<=d;j++)z+=f[d-j]*s[i-j];
     s.push(-z);
   }
   let e=[1n];
   for(let j=1;j<=d;j++){
     let z=0n;for(let i=1;i<=j;i++)z+=(i%2?1n:-1n)*e[j-i]*s[k*i];
     chk(z%BigInt(j)===0n,"Newton divisibility");e.push(z/BigInt(j))
   }
   return e.reduce((a,v,j)=>a+((d-j)%2?-v:v),0n)
 }
 const counts={dependent_cases:0,dependent_admitted:0,polynomial_values:0,prime_value_cases:0,source_hits:0,aggregate_divisibility:0,resultants:0};
 let fixtures=[];
 for(let beta of [2,5])for(let d=1;d<=4;d++)for(let s=-4;s<=4;s++)for(let h=0;h<=5;h++){
   const v=power(beta,Math.max(-s,0)+d*h)-power(beta,Math.max(s,0));
   if(v<=1n||v>10000000000n)continue;
   for(let c=1;c<=20;c++)if(v%BigInt(c)===0n){
     const p=v/BigInt(c);if(p===2n||p===5n||!prime(p))continue;counts.dependent_cases++;
     for(let n=1;n<=24;n++)if(modpow(beta,n,p)===p-1n){
       const t=d*h-s;chk(t>0&&t%2===0,"parity");const l=power(beta,t/2)-1n,r=l+2n;
       chk(l*r%p===0n&&(l%p===0n||r%p===0n),"split divisibility");
       chk(p<BigInt(c+1)**2n,"dependent prime bound");counts.dependent_admitted++;
     }
   }
 }
 const polys=[[-3n,1n],[-2n,1n],[-1n,1n],[-3n,0n,1n],[-1n,-1n,1n],[-2n,1n,1n],[-3n,2n,1n],[-2n,0n,0n,1n],[-5n,1n,0n,1n],[-7n,0n,-1n,1n]];
 for(let beta of [2,5])for(let i=0;i<polys.length;i++){
   const f=polys[i],ps=new Set();
   for(let h=0;h<=8;h++){
     let x=power(beta,h),v=f.reduce((s,c,j)=>s+c*x**BigInt(j),0n);
     counts.polynomial_values++;if(v<=1n||v>1000000000000n)continue;
     for(let c=1;c<=12;c++)if(v%BigInt(c)===0n){const p=v/BigInt(c);if(p!==2n&&p!==5n&&prime(p)){ps.add(p);counts.prime_value_cases++}}
   }
   for(let n=1;n<=32;n++){
     const R=resultant(f,2*n);counts.resultants++;
     const hits=[...ps].filter(p=>modpow(beta,n,p)===p-1n);counts.source_hits+=hits.length;
     const Q=hits.reduce((a,p)=>a*p,1n);
     chk(gcd(power(beta,n)+1n,R)%Q===0n,"common gcd aggregate");counts.aggregate_divisibility++;
     if(hits.length>1&&fixtures.length<15)fixtures.push({b:beta,i,n,hits:hits.map(String)});
   }
 }
 return {counts,fixtures}
}
const a=independent(),b=independent();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({...a,replayEqual:true},null,2));
