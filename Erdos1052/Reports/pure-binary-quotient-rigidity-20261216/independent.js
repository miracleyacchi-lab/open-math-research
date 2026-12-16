const pow2 = x => 1n << BigInt(x);
function Q(m,r) {let x=pow2(m),z=1n; for(let j=1;j<r;j++) z=x*z+BigInt(j%2?-1:1);return z;}
// Odd r polynomial via Horner. Q_1=1.
let n=0;
for(let m=1;m<=40;m++) for(let r=3;r<=21;r+=2){
  const x=pow2(m),D=m*(r-1),z=Q(m,r),y=pow2(D);
  if(z*(x+1n)!==pow2(m*r)+1n || z<=pow2(D-1)||z>=y || z*x<=y*(x-1n))throw Error('quotient');
  let p=z;
  for(let i=m;i>=2;i--){let u=(p+1n)/2n;if((p+1n)%4n!==2n)throw Error('odd child');p=u;}
  if(p+1n!==pow2(m+1)*Q(m,r-2) || Math.floor(D/(m+1))>r-2)throw Error('ladder');n++;
}
console.log('quotient and ladder checks:',n);
function modpow(a,n,p){let z=1n;while(n){if(n&1n)z=z*a%p;a=a*a%p;n>>=1n;}return z;}
let m=8n;
for(let t=3;t<=1000;t++,m*=2n){let i=m%12n===4n?5n:3n;if(![4n,8n].includes(m%12n)||i>m||(1n+modpow(2n,i,13n)*(modpow(2n,m,13n)-1n))%13n!==0n)throw Error('mod13');}
if(1n+8n*15n!==121n||Q(2,5)!==205n||Q(2,3)!==13n||(Q(2,3)+1n)/2n!==7n)throw Error('small');
for(let m=1;m<=100;m++)if(Q(m,3)%5n===0n)throw Error('5');
console.log('modular obstructions and mod-5 nonpayment: PASS');
for(const g of [1,2,4,8])for(const seq of [[3,3,5],[5,3,7],[7,5,3],[3,11],[13],[]]){let m=g,v=pow2(g)+1n;for(const r of seq){v*=Q(m,r);m*=r;}if(v!==pow2(m)+1n)throw Error('factorization');}
console.log('disjoint source factorization identities: 24 PASS');
const comp=[64n,3n,5n,7n,13n],n0=comp.reduce((x,y)=>x*y,1n);if(n0!==87360n||comp.reduce((x,y)=>x*(y+1n),1n)!==2n*n0||65n!==5n*Q(2,3)||13n+1n!==2n*7n||7n+1n!==8n)throw Error('UPN');
console.log('actual UPN 87360 and pure block: PASS');
