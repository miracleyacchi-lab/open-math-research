// Independent BigInt arithmetic replay; not a proof of ESS/CZ.
const assert=x=>{if(!x)throw Error("check")};
function fac(n){let f=[];for(let d=2;d*d<=n;d++){let k=0;while(n%d===0){n/=d;k++}if(k)f.push([d,k])}if(n>1)f.push([n,1]);return f}
function ds(n){let a=[];for(let i=1;i<=n;i++)if(n%i===0)a.push(i);return a}
function mu(n){let f=fac(n);return f.some(([p,k])=>k>1)?0:(f.length%2?-1:1)}
function phi(n){return fac(n).reduce((a,[p,k])=>a*(p-1)*p**(k-1),1)}
function power(a,n){return BigInt(a)**BigInt(n)}
function modpow(a,n,p){let v=1n;a=BigInt(a);n=BigInt(n);p=BigInt(p);while(n){if(n&1n)v=v*a%p;a=a*a%p;n>>=1n}return v}
function order(a,p,k){let t=(p-1)*p**(k-1),m=power(p,k);for(let [q] of fac(t))while(t%q===0&&modpow(a,t/q,m)===1n)t/=q;return t}
let c={packet:0,positive:0,prime_limit:0,limit_fixed:0,order:0,affine:0,controls:0};
for(let beta of [2,5,13])for(let b of [1,2,4,8]){
 let Q={};for(let d=1;d<64;d+=2){let f=fac(d),R=f.reduce((a,[p])=>a*p,1),m=b*d/R,D=b*phi(d),V=power(beta,b*d)+1n;
 let den=ds(d).filter(j=>j<d).reduce((a,j)=>a*Q[j],1n);assert(V%den===0n);let q=V/den;Q[d]=q;assert(q>1n);
 let A=1n,B=1n;for(let j of ds(R)){let z=power(beta,m*j);if(mu(R/j)>0){A*=z+1n;B*=z}else{A*=z;B*=z+1n}}assert(q*B===A*power(beta,D));c.packet++;
 if(mu(R)===1){assert(A>B);c.positive++}
 if(f.length===1&&f[0][1]===1){assert(A*(power(beta,b)+1n)>B*power(beta,b));c.prime_limit++}
 for(let [r,k] of f)if(k===1){let U=1n,W=1n;for(let j of ds(R/r)){let z=power(beta,m*j);if(mu(R/j)>0){U*=z+1n;W*=z}else{U*=z;W*=z+1n}}assert(U*Q[d/r]===W*power(beta,b*phi(d/r)));c.limit_fixed++}
 }}
for(let r of [3,5,7,11,13,17,19,31,1093]){let o=order(2,r,1),v=1;while(modpow(2,o,power(r,v+1))===1n)v++;for(let k=1;k<=4;k++){assert(order(2,r,k)===o*r**Math.max(0,k-v));c.order++}}
for(let p=3;p<50;p+=2)for(let t=0;t<16;t++){let q=BigInt(p),A=1n,B=1n;for(let i=0;i<=t;i++){A*=q+1n;B*=q;if(i<t)q=2n*q-1n}assert(q===power(2,t)*BigInt(p-1)+1n);assert(A*BigInt(p-1)<=B*BigInt(p+1));c.affine++}
for(let a=2;a<=300;a+=4){if(modpow(2,a,125)===124n)assert(a%50===0);c.controls++}let R=(power(2,50)+1n)/(power(2,10)+1n);assert(R%5n===0n&&R%25n!==0n&&R/5n%3n===2n);
console.log(JSON.stringify(c));
