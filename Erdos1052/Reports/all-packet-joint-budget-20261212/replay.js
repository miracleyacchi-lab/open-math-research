function replay(){
const gcd=(a,b)=>b?gcd(b,a%b):a;
const f=(a,b=1n)=>{let g=gcd(a,b);return [a/g,b/g]};
const mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]);const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
const U=p=>f(BigInt(p+1),BigInt(p-1));
const sieve=Array(10000).fill(true);sieve[0]=sieve[1]=false;
for(let p=2;p*p<10000;p++)if(sieve[p])for(let q=p*p;q<10000;q+=p)sieve[q]=false;
const DP=new Map();for(let p=9999;p>=3;p--)if(sieve[p]&&p!==5){let B=2*p*(p+2)-1,z=U(B);for(let q=2*p-1;q<B;q=2*q+1){let v=q>=10000?U(q):DP.get(q);if(v&&le(z,v))z=v;if(q>=10000)break;}DP.set(p,mul(f(BigInt(p+1),BigInt(p)),z))}
const caps=[3,7,31,127,8191].map(p=>DP.get(p));const prod=a=>a.reduce(mul,[1n,1n]);const tail=f(49152n,49151n);
const full=prod([...caps,tail]),no3=prod([...caps.slice(1),tail]),no7=prod([caps[0],...caps.slice(2),tail]);
if(!le(full,f(512n,257n))||!le(no3,f(4n,3n))||!le(no7,f(8n,5n)))throw Error("caps");
let profiles=0;function rec(r,E,O,N,P){if(r===0){if(E+O!==P)throw Error("product");if(N>0&&O>E&&N!==O&&27n*(O-E)**2n>E**3n)throw Error("amgm");profiles++;return}for(let a=1n;a<=5n;a++)rec(r-1,E+a*O,O+a*E,N+a,P*(a+1n))}
for(let r=0;r<=6;r++)rec(r,1n,0n,0n,1n);
let packet=0;for(let b of [1,2,4,8])for(let u=1;u<100;u+=2){let ds=[];for(let d=1;d<=u;d+=2)if(u%d===0)ds.push(d);let Q=new Map();for(let d of ds){let x=(1n<<BigInt(b*d))+1n;for(let j of ds)if(j<d&&d%j===0){if(x%Q.get(j)!==0n)throw Error("division");x/=Q.get(j)}Q.set(d,x);let ps=[];for(let p=3;p<=d;p+=2)if(sieve[p]&&d%p===0)ps.push(p);if(ps.length%2===0){let m=ps.reduce((z,p)=>z/p,d),phi=ps.reduce((z,p)=>z*(p-1),m),v=1n<<BigInt(b*phi),X=1n<<BigInt(b*m);if(!(v<x&&x*X<=v*(X+1n)))throw Error("normalization");packet++}}if([...Q.values()].reduce((a,b)=>a*b,1n)!==(1n<<BigInt(b*u))+1n)throw Error("factorization")}
const s=a=>a.map(String).join("/");
return {caps:caps.map(s),full:s(full),no3:s(no3),no7:s(no7),profiles,packet};
}
console.log(JSON.stringify(replay()));
