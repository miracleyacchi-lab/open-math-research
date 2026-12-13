'use strict';
const assert=require('node:assert/strict');
const pow=(b,k)=>b**BigInt(k);
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function vp(n,p){let k=0;while(n%p===0n){n/=p;k++}return k}
let out={repunit:0,charge:0,cycles:0,terminal:0,factors:0,residues:0,euler:0};
for(let g=1;g<=15;g++)for(let t=2;t<=7;t++){
 const B=pow(2n,g),P=g*t,r=(t-1)*g-1,h=g+1,M=pow(B,t);
 let A=0n;for(let j=0;j<t;j++)A+=pow(B,j);
 const d=A-2n;assert.equal(gcd(A,d),1n);assert.equal(A*(B-1n),M-1n);
 assert.equal(pow(2n,h)*(pow(2n,r)*(d-A)+A)-A,d);out.repunit++;
 assert(pow(5n,vp(A,5n))<=5n*BigInt(P));out.charge++;
 for(let ell=1;ell<=9;ell++){
  const k=1+P*ell;const U=pow(2n,k);assert.equal((U+d)%A,0n);
  const p=(U+d)/A;let v=p;for(let j=0;j<r;j++)v=2n*v-1n;
  const final=pow(2n,h)*v-1n;
  assert.equal(final*A,U*M+d);out.cycles++;
  if(t===2){let m=2*ell+1;assert.equal(v*A,pow(B,m)+1n);
   for(let f=3;f<m;f+=2)if(m%f===0){const z=(pow(B,f)+1n)/A;assert(z>1n&&z<v&&v%z===0n);out.factors++}
   for(const q of [3n,5n])if(A%q===0n&&BigInt(m)%q===0n)assert.equal(v%q,0n);
  }
 }
 for(let j=0;j<=22;j++){let D=d;for(let k=0;k<j;k++)D=2n*D-A;assert.equal(D===1n,t===2&&j===g-1);out.terminal++}
}
for(let a=2;a<170;a+=2)for(const q of [2,3,5,7,11,13,17,19,23]){
 const roots=new Set([0]);for(let x=0;x<q;x++)if((a*x-1)%q===0)roots.add(x);
 assert.equal(roots.size,a%q===0?1:2);assert(roots.size<q);out.residues++;
}
// Check truncated single-prime Euler factor by clearing the exact denominator.
for(const q of [3n,5n,7n,11n,13n,17n,19n])for(let J=1;J<=10;J++){
 const den=(q-2n)*pow(q,J);let sum=den;
 for(let e=1;e<=J;e++)sum+=(q-1n)*pow(q,J-e);
 assert.equal(sum,den+pow(q,J)-1n);out.euler++;
}
console.log(JSON.stringify(out));
