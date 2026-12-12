const C={signed_products:0,complements:0,majority:0,positive_tails:0};
const pow=(b,n)=>BigInt(b)**BigInt(n), gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
const bits=m=>Array.from({length:5},(_,j)=>j+1).filter(j=>m&(1<<(j-1)));
for(let b=2;b<=5;b++){
 for(let i=0;i<32;i++)for(let j=0;j<32;j++)for(const e of [-1,1])for(const d of [-1,1]){
  const A=bits(i),B=bits(j),a=Math.max(0,...A),z=Math.max(0,...B),H=a+z;
  const U=3n*pow(b,a)+BigInt(e)*A.reduce((s,h)=>s+pow(b,a-h),0n), V=4n*pow(b,z)+BigInt(d)*B.reduce((s,h)=>s+pow(b,z-h),0n);
  let W=12n*pow(b,H); for(const h of A) W+=BigInt(e*4)*pow(b,H-h);for(const h of B)W+=BigInt(d*3)*pow(b,H-h);for(const h of A)for(const k of B)W+=BigInt(e*d)*pow(b,H-h-k);
  if(W!==U*V||(A.length&&B.length&&gcd(W,pow(b,H))!==1n))throw Error('signed');C.signed_products++;
 }
 for(let i=0;i<32;i++){let A=bits(i),D=pow(b,5),U=3n*D-A.reduce((s,h)=>s+pow(b,5-h),0n),V=3n*D*BigInt(b-1)-D+1n;for(let h=1;h<=5;h++)if(!A.includes(h))V+=BigInt(b-1)*pow(b,5-h);if(U*BigInt(b-1)!==V)throw Error('comp');C.complements++}
}
function pop(n){let s=0;while(n){s+=n&1;n>>=1}return s}
for(let k=1;k<=6;k++)for(let w=0;w<1<<(2*k);w++)for(let c=0;c<=1;c++){let count=c?pop(w):2*k-pop(w);if(count<=k)continue;let v=(w>>1)|(c<<(2*k-1));if((c?pop(v):2*k-pop(v))<=k)throw Error('slide');for(let old=0;old<=1;old++){let z=(old)|(w<<1)|(c<<(2*k+1));if((c?pop(z):2*k+2-pop(z))<=k+1)throw Error('grow')}C.majority++}
for(let b=2;b<=4;b++)for(let r=1;r<=4;r++)for(let m=0;m<4**r;m++){
 let c=[1n];for(let i=0;i<r;i++){let mask=(m>>(2*i))&3;let z=Array(c.length+2).fill(0n);for(let h=0;h<c.length;h++){z[h]+=2n*c[h];if(mask&1)z[h+1]+=c[h];if(mask&2)z[h+2]+=c[h]}c=z}
 let H=4,M=2,J=2*r+4,D=pow(b,J),total=0n,rhs=0n;
 for(let n=0;n<c.length;n++){for(let m0=0;m0<=M;m0++)if(n>m0)total+=c[n]*pow(b,J+m0-n);rhs+=c[n]*(n<=H?D:pow(b,J+M+1-n))}
 if(total*BigInt(b-1)>rhs)throw Error('positive');C.positive_tails++;
}
if(!(5*5>2*12))throw Error('constant');
console.log(JSON.stringify(Object.fromEntries(Object.entries(C).sort())));
