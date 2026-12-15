const gcd=(a,b)=>b===0n?a:gcd(b,a%b);class F{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);const g=gcd(n<0n?-n:n,d);this.n=n/g;this.d=d/g} add(x){return new F(this.n*x.d+x.n*this.d,this.d*x.d)} sub(x){return this.add(new F(-x.n,x.d))} mul(x){return new F(this.n*x.n,this.d*x.d)} div(x){return new F(this.n*x.d,this.d*x.n)} lt(x){return this.n*x.d<x.n*this.d}}
const f=(n,d=1n)=>new F(n,d),Q=5n**16n;
// Sum parity classes by separate geometric progressions, not the simplified coefficient.
let s=f(2,3).mul(f(1,Q)).add(f(1,3).mul(f(1,5n*Q))).div(f(24,25));
for(const [h,w,d] of [[3n,16n,23n],[5n,16n,7n],[2n,17n,11n],[7n,16n,71n]]){const x=2n**h*5n**w;if((x-1n)%d!==0n||x-1n<=d)throw Error('factor');s=s.sub(f(1,x))}
// High h tail: odd h starts with even w, even h starts with odd w.
s=s.add(f(1,2n**39n).mul(f(1,24).add(f(5,48))).div(f(3,4)));
let n=0n;for(let h=1n;h<=53n;h++)for(let w=0n;h+2n*w<=53n;w++)n++;
const tail=f(2n*n+8n*27n+5n,2n**53n),removed=f(21,25).div(f(Q).sub(f(1,3))).add(f(2).mul(s).div(f(1).sub(f(1,Q))));
const err=f(2,2n**40n).add(f(2).mul(f(1,5n**41n).add(removed).add(tail)));
if(n!==729n||!err.lt(f(1,2n**35n)))throw Error('gap');console.log('independent strict gap ratio',Number(err.n)/Number(err.d)*2**35,'tail leaf count',String(n));
