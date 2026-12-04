const audit = function audit(){
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const f=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]);const inv=a=>[a[1],a[0]];
const le=(a,b)=>a[0]*b[1]<=a[1]*b[0];const lt=(a,b)=>a[0]*b[1]<a[1]*b[0];
const eq=(a,b)=>le(a,b)&&le(b,a);
const assert=(x)=>{if(!x)throw Error("exact comparison failed")};
const pow=(a,b)=>BigInt(a)**BigInt(b);
function pf(n){const p=[];for(let d=2;d*d<=n;d++)if(n%d===0){let e=0;while(n%d===0){n/=d;e++}p.push([d,e])}if(n>1)p.push([n,1]);return p}
function mu(n){const p=pf(n);return p.some(x=>x[1]>1)?0:p.length%2?-1:1}
function rad(n){return pf(n).reduce((a,p)=>a*p[0],1)}
function phi(n){return pf(n).reduce((a,p)=>a/p[0]*(p[0]-1),n)}
function chi(v){return ((v*v-1)/8)%2===0?1:-1}
function norm(n0,m,side){let r=f(1);for(let v=1;v<=m;v+=2)if(m%v===0){let e=mu(m/v);if(!e)continue;let w=n0*v;let p=pow(2,w);let s=p+1n+BigInt(side*chi(w))*pow(2,(w+1)/2);let z=f(s,p);r=mul(r,e===1?z:inv(z))}return r}
function nonsplit(k,m){let r=f(1);for(let v=1;v<=m;v+=2)if(m%v===0){let e=mu(m/v);if(!e)continue;let z=f(pow(2,k*v)+1n,pow(2,k*v));r=mul(r,e===1?z:inv(z))}return r}
const prod=xs=>xs.reduce(mul,f(1));
let counts={split:0,nonsplit:0,decomposition:0,prime_seeds:0,comparisons:0};
function test(x){assert(x);counts.comparisons++}
const no7=prod([f(256,243),f(64,63),f(3072,3071)]), pure=mul(f(56,45),no7), three=mul(f(8,5),no7);
test(lt(pure,f(4,3)));test(lt(mul(f(7,4),no7),f(2)));test(lt(mul(f(33808,32767),three),f(2)));test(lt(f(266272,262143),f(320,313)));test(lt(f(205,48),f(5)));
test(eq(prod([f(314,313),f(158,157),f(80,79)]),f(320,313)));
for(let m=1;m<=151;m+=2){
for(const n0 of [1,3,5,7,9,11,13]){
let k=n0*m/rad(m);
for(const side of [-1,1]){let x=norm(n0,m,side);
test(le(f(384,2665),x));if(n0*m%15)test(le(x,f(205,48)));
if(k===3)test(le(x,f(7,4)));if(k===5)test(le(x,f(31,24)));if(k>=7)test(le(x,f(4,3)));if(k===11)test(le(x,f(33808,32767)));if(k>=13)test(le(x,f(266272,262143)));
counts.split++;
}
}
for(const k of [1,2,3,4,5,7,8]){let x=nonsplit(k,m),b=pow(2,k*m/rad(m));test(le(x,f(b+1n,b)));counts.nonsplit++}
if(m>1&&m%3&&m%5){for(const side of [-1,1]){let x=mul(norm(1,m,side),f(pow(2,phi(m))));let y=mul(norm(1,3*m,side),f(pow(2,phi(3*m))));let z=mul(norm(3,m,side),f(pow(2,3*phi(m))));test(x[1]===1n&&y[1]===1n&&z[1]===1n&&x[0]>1n&&eq(z,mul(x,y)));counts.decomposition++}}
}
for(const [d,p] of [[3,13],[5,41],[7,29],[9,109],[11,2113]]){test(pf(p).length===1&&pf(p)[0][0]===p&&pf(p)[0][1]===1&&(pow(2,2*d)+1n)%BigInt(p)===0n);counts.prime_seeds++}
return {...counts,pure_no3:pure.join("/"),pure_three_no7:three.join("/"),scope:"exact finite regression, not a universal proof or actual H2 balance"}
};
console.log(JSON.stringify(audit(),null,2));
