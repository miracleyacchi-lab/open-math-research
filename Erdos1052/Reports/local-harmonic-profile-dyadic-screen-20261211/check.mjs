// Exact arithmetic replay, no external dependencies. Synthetic controls are not UPN witnesses.
function run(){
const gcd=(a,b)=>b?gcd(b,a%b):a;
const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
const pow=(a,b,m)=>{a=BigInt(a);b=BigInt(b);m=BigInt(m);let x=1n;while(b){if(b&1n)x=x*a%m;a=a*a%m;b>>=1n}return x};
const vp=(n,p)=>{let c=0;while(n%p===0n){n/=p;c++}return c};
const ok=(x)=>{if(!x)throw Error("assertion failed")};
let orders=0,pairs=0,crt_cases=0,color_cases=0,vertices=0,relaxed=0;
for(let l=3;l<150;l++)if(prime(l))for(let r=0;r<vp(BigInt(l-1),2n);r++){let A=[];for(let x=1;x<l;x++)if(pow(x,2**r,l)===BigInt(l-1))A.push(x);ok(A.length===2**r);orders++;for(let x of A)for(let j=1;j<24;j+=2){ok(pow(x,2**r*j,l)===BigInt(l-1));pairs++}}
for(let [r,L] of [[0,[3,5,7,11]],[1,[5,13,17]],[2,[17,41]],[3,[17,97]]]){let m=L.reduce((a,b)=>a*b,1),c=0;for(let x=0;x<m;x++)if(gcd(x,m)===1&&L.every(l=>pow(x,2**r,l)!==BigInt(l-1)))c++;ok(c===L.reduce((a,l)=>a*(l-1-2**r),1));crt_cases++}
for(let X of [5,7,10,15,20,30,40,50]){let P=[],c=new Map;for(let p=X+1;p<=X*X;p++)if(prime(p))P.push(p);for(let p of P){let ch=P.filter(q=>(p+1)%q===0);ok(ch.length<=1);c.set(p,ch.length?1-c.get(ch[0]):0)}for(let p of P)for(let q of P)if(c.get(p)===c.get(q))ok((p+1)%q!==0);color_cases++;vertices+=P.length}
for(let [P,a,H,D] of [[[5,7],12,[3],[279679,282001]],[[7,11],30,[3],[90546634751,90546681653]]]){let X=[[2,a],...P.map(p=>[p,1]),...H.map(p=>[p,a]),...D.map(p=>[p,3])];ok(X.every(([p])=>prime(p)));let b=X.reduce((z,[p,f])=>z*(BigInt(p)**BigInt(f)+1n),1n),n=X.reduce((z,[p,f])=>z*BigInt(p)**BigInt(f),1n);ok(vp(b,2n)===a+1);for(let p of P)ok(vp(b,BigInt(p))===1);ok(b!==2n*n);relaxed++}
return {orders,pairs,crt_cases,color_cases,vertices,relaxed}}

console.log(JSON.stringify(run()));
