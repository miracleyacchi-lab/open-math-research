console.log(JSON.stringify((function replay(){
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const ds=n=>{const d=[];for(let i=1;i<=n;i++)if(n%i===0)d.push(i);return d};
const fac=n=>{const r=[];for(let p=2;p*p<=n;p++){if(n%p===0){let a=0;while(n%p===0){n/=p;a++}r.push([p,a])}}if(n>1)r.push([n,1]);return r};
const mu=n=>{const f=fac(n);return f.some(x=>x[1]>1)?0:(f.length%2?-1:1)};
const pow=(a,n)=>a**BigInt(n);
const v=(n,p)=>{let k=0;while(n%p===0n){n/=p;k++}return k};
const assert=x=>{if(!x)throw Error("failed")};
const out={profiles:0,positive:0,unitary:0,valuation:0,rank:0,collision:0,low_rank:0};
for(let b of [1,2,4,8])for(let u=1;u<=251;u+=2){
const A=pow(2n,b), B=pow(A,u)+1n, f=fac(u), N=f.reduce((a,x)=>a+x[1],0), r=f.length, div=ds(u), map=new Map();
for(const d of div){let num=1n,den=1n;for(const j of ds(d)){let z=pow(A,j)+1n,k=mu(d/j);if(k===1)num*=z;else if(k===-1)den*=z}assert(num%den===0n);map.set(d,num/den)}
assert([...map.values()].reduce((a,x)=>a*x,1n)===B);out.profiles++;
let bad=0,badsq=0,E=0;
for(const d of div){let Q=map.get(d), fd=fac(d), even=fd.length%2===0; if(even){let phi=d;for(const [p]of fd)phi=phi/p*(p-1);let rad=fd.reduce((a,x)=>a*x[0],1), base=pow(A,phi), T=pow(A,d/rad);assert(Q>base&&Q*T<=base*(T+1n));out.positive++;E++;if(gcd(Q,BigInt(u))>1n){bad++;if(fd.every(x=>x[1]===1))badsq++}}
if(gcd(Q,BigInt(u))===1n){assert(B%Q===0n&&gcd(Q,B/Q)===1n);out.unitary++}
for(const [p,alpha]of f){let P=BigInt(p);if(B%P!==0n)continue;let s=div.find(t=>(pow(A,t)+1n)%P===0n);let expected=d===s?v(pow(A,s)+1n,P):0;let t=s;for(let j=1;j<=alpha;j++){t*=p;if(t===d)expected=1}assert(v(Q,P)===expected);out.valuation++}
}
if(r){assert(bad<=N-f[0][1]+1&&badsq<=r);out.collision++}
if(r>=2){assert(E>=2**(r-1)+2**(r-2)*(N-r));out.rank++}
if(r===2&&f[0][1]===1){const [p]=f[0],[q,beta]=f[1];if((pow(A,p)+1n)%BigInt(q)===0n&&(A+1n)%BigInt(q)!==0n){for(let j=1;j<=beta;j++)assert(gcd(map.get(q**j),BigInt(u))===1n);out.low_rank++}}
}
return out;
})()));
