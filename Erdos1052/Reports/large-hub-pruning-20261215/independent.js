const assert=require('assert');
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
class Rat{constructor(a,b=1n){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);this.a=a/g;this.b=b/g;}add(r){return new Rat(this.a*r.b+r.a*this.b,this.b*r.b)} mul(r){return new Rat(this.a*r.a,this.b*r.b)} lt(r){return this.a*r.b<r.a*this.b}}
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
const ps=[];for(let p=2;p<=100000;p++)if(prime(p))ps.push(BigInt(p));
const B56=2n**56n;let xs=[];
// Enumerate by powers of 2 first (independent ordering and trial-divisor list).
for(let h=1;2n**BigInt(h)<=B56;h++)for(let w=0;2n**BigInt(h)*5n**BigInt(w)<=B56;w++){
 let x=2n**BigInt(h)*5n**BigInt(w),p=x-1n;
 if(!(w===0?prime(h):(h+w)%2===1&&gcd(h,w)===1))continue;
 if(p>=3n&&ps.every(r=>r*r>p||p%r!==0n))xs.push(x);
}
// Sum a rectangular finite strip in w, then close the remaining geometric series.
function parityTail(k){let B=2n**BigInt(k),T=new Rat(0);for(let w=0;w<100;w++){
 let x=2n**BigInt(1+w%2)*5n**BigInt(w);while(x<=B)x*=4n;T=T.add(new Rat(4,x*3n));
}for(let w=100;w<=101;w++)T=T.add(new Rat(25,18n*2n**BigInt(1+w%2)*5n**BigInt(w)));return T;}
for(const [k,a0,want] of [[43,40,54],[44,37,56]]){
 let B=2n**BigInt(k),N=xs.filter(x=>x<=B).length,T=parityTail(56);
 for(let x of xs)if(x>B)T=T.add(new Rat(1,x));
 assert.equal(N,want);assert(T.mul(new Rat(8n*B)).lt(new Rat(23)));
 let total=new Rat(4*N,B).add(T.mul(new Rat(8))).add(new Rat(2,5n**41n)).add(new Rat(2,2n**BigInt(a0)));
 assert(total.lt(new Rat(1,2n**35n)));let H=k-2,W=18;
 assert(2n**BigInt(H+1)*5n>=2n*B&&2n*5n**BigInt(W+1)>=2n*B);
 console.log(`cutoff k=${k}, a0=${a0}, candidates=${N}, 8BT<23, H<=${H}, W<=${W}`);
}
for(let p=3n;p<=10000n;p++)assert(8n*(p-1n)**3n-p*(3n*p*p-3n*p+1n)>=0n);
assert(new Rat(6,2n**40n).lt(new Rat(1,2n**37n)));
console.log('Euler factor and gap constants PASS');
