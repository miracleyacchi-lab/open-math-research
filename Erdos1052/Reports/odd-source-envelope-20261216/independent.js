// Independent verification: Eratosthenes, trial division by primes, fixed-point termwise rounding.
const T=500000, S=1000000000000n;
const composite=new Uint8Array(T+2); const primes=[];
for(let p=2;p<=T+1;p++){if(!composite[p]){primes.push(p);if(p*p<=T+1)for(let q=p*p;q<=T+1;q+=p)composite[q]=1;}}
const ceil=(a,b)=>(a+b-1n)/b;
function logup(p){p=BigInt(p);let a=0n;for(let j=1n;j<=7n;j++){let d=j*p**j;a+=j%2n?ceil(S,d):-(S/d);}return a;}
const P=primes.filter(p=>p>=7&&p<=T&&p%3===1), ch=new Map();
for(let p of P){let x=p+1, c=[],ok=true;for(let q of primes){if(q*q>x)break;if(x%q)continue;let a=0;while(x%q===0){x/=q;a++;}if(q!==2&&q!==5){c.push(q);if(a!==1)ok=false;}}if(x>1&&x!==2&&x!==5)c.push(x);if(ok)ch.set(p,c);}
let h=1,p2=2n,tail=0n;while(p2<=BigInt(T+1)){let x=p2;while(x<=BigInt(T+1))x*=5n;tail+=ceil(5n*S,x);h++;p2*=2n;}tail+=ceil(10n*S,p2);
let low=0n;for(let j=0n;j<12n;j++)low+=2n*S/((2n*j+1n)*3n**(2n*j+1n));low-=ceil(S,2n**16n)+ceil(S,5n**8n);
const required=[7,13,19,31,37,61,73,79,103,127,157,199,313,397,499];
function calc(omit,owner){let A=new Set();for(let p of P){if(p===omit||!ch.has(p))continue;let c=ch.get(p);if(c.every(q=>A.has(q)&&(!owner.has(q)||owner.get(q)===p)))A.add(p);}
let d=new Map(),b=tail+logup(3);for(let p of [...A].reverse()){let best=ceil(2n*S,BigInt(Math.max(T,2*p-2)));for(let q=2*p-1;q<=T;q+=2*p){if(d.has(q)&&d.get(q)>best)best=d.get(q);}let v=logup(p)+best;d.set(p,v);if(!ch.get(p).length)b+=v;}return [b,A.size];}
let owner=new Map();console.log('target lower',String(low),'tail',String(tail),'base',calc(-1,owner).map(String));
for(let p of required){let [b]=calc(p,owner);if(b>=low)throw Error('not forced '+p);console.log('forced',p,String(b));}
for(let p of required)for(let q of ch.get(p)){if(owner.has(q)&&owner.get(q)!==p)throw Error('conflict');owner.set(q,p);}
console.log('owner bound',calc(-1,owner).map(String));
// Explicit congruences used in the deductions.
for(let [b,p,m] of [[5,13,4],[2,13,12],[2,157,52]]){let x=1,k=0;do{x=x*b%p;k++}while(x!==1);if(k!==m)throw Error('order');console.log('order',b,p,k);}
let [base]=calc(-1,new Map());if(base-logup(3)>=low)throw Error('no3');
let mx=ceil(2n*S,16n),alt=logup(11)+ceil(2n*S,42n);if(alt>mx)mx=alt;
let no7=logup(3)+mx+tail;for(let p of P)if(p!==7&&ch.has(p)&&!ch.get(p).length)no7+=ceil(2n*S,BigInt(p-1));
if(no7>=low)throw Error('no7');console.log('all parities: no3 upper',String(base-logup(3)),'no7 upper',String(no7));
for(let p of required)if(calc(p,new Map())[0]+ceil(2n*S,BigInt(T))>=low)throw Error('late3 parent '+p);
console.log('same forced core if 3 has no parent <= T, extra',String(ceil(2n*S,BigInt(T))));
