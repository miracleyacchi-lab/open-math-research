const assert=require('node:assert/strict');
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function rat(a,b=1n){let d=gcd(a,b);return [a/d,b/d]}
const mul=([a,b],[c,d])=>rat(a*c,b*d), div=([a,b],[c,d])=>rat(a*d,b*c);
const one=[1n,1n], product=xs=>xs.reduce(mul,one), eq=(x,y)=>assert.deepEqual(x,y);
const h=([a,b])=>a>b?a:b;
function verify(xs){xs.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);const T=product(xs.map(x=>x[1]));let R=one;const m=BigInt(xs.length),U=4n*m*3n**m;
 for(const [t,F] of xs){const [a,b]=div(T,R),d=a>b?a-b:b-a;assert(d*t<=U*b);if(d)assert(d*h(T)*h(R)>=b);const next=mul(R,F);assert(h(next)<=h(R)*h(F));R=next}eq(R,T);return xs.length}
const data=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],...[3,5,7,13].map(p=>[p,1])],[[2,18],[5,4],...[3,7,11,13,19,37,79,109,157,313].map(p=>[p,1])]];
let rows=0,blocks=0,prefixes=0;
for(const a of data){const E=new Map(a.map(([p,f])=>[BigInt(p),BigInt(f)])),S=[...E.keys()].filter(p=>p===2n||E.get(p)>1n),P=[...E.keys()].filter(p=>!S.includes(p));
const component=p=>p**E.get(p);const children=p=>P.filter(q=>(component(p)+1n)%q===0n);const owner=new Map;
function visit(p,q){assert(!owner.has(p));owner.set(p,q);for(const v of children(p))visit(v,q)}
for(const q of S)for(const p of children(q))visit(p,q);assert.equal(owner.size,P.length);
let Tglobal=one;
for(const q of S){const V=P.filter(p=>owner.get(p)===q),F=rat(component(q)+1n,component(q));let smooth=(component(q)+1n)*V.reduce((z,p)=>z*(p+1n),1n)/V.reduce((z,p)=>z*p,1n);const T=rat(smooth,component(q));eq(T,mul(F,product(V.map(p=>rat(p+1n,p)))));for(const r of S)while(smooth%r===0n)smooth/=r;assert.equal(smooth,1n);rows++;Tglobal=mul(Tglobal,T);
const starts=V.filter(p=>!children(p).some(u=>p+1n===2n*u));const used=new Set,signed=[[component(q),F]],whole=[[component(q),F]];
for(const t of starts){let u=t,pr=rat(t+1n,t),len=0n;assert(!used.has(t));used.add(t);while(V.includes(2n*u-1n)){let p=2n*u-1n;assert(!used.has(p));used.add(p);u=p;pr=mul(pr,rat(p+1n,p));len++}eq(pr,mul(rat(t+1n,t-1n),rat(u-1n,u)));assert(len<=t-2n&&u<=t*2n**t&&h(pr)<=2n**(3n*t));signed.push([t,rat(t+1n,t-1n)],[u,rat(u-1n,u)]);whole.push([t,pr]);blocks++}
assert.equal(used.size,V.length);eq(product(signed.map(x=>x[1])),T);eq(product(whole.map(x=>x[1])),T);prefixes+=verify(signed)+verify(whole)}eq(Tglobal,[2n,1n])}
function prime(n){if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true}
let chains=0;for(let t=3n;t<502n;t+=2n){if(!prime(t))continue;assert((2n**(t-1n)*(t-1n)+1n)%t===0n);let prod=one;for(let j=0n;;j++){let u=2n**j*(t-1n)+1n;if(!prime(u))break;prod=mul(prod,rat(u+1n,u));eq(prod,mul(rat(t+1n,t-1n),rat(u-1n,u)));assert(j<=t-2n&&h(prod)<=2n**(3n*t));chains++}}
console.log('known UPN source rows',rows,'blocks',blocks,'prefixes',prefixes,'prime chain prefixes',chains,'PASS');
