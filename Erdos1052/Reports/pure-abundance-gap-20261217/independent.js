const B=4096;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function rat(a,b){let g=gcd(a,b);return [a/g,b/g]}
function mul(a,b){return rat(a[0]*b[0],a[1]*b[1])}
function add(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function lt(a,b){return a[0]*b[1]<b[0]*a[1]}
function assert(v){if(!v)throw Error('failed')}
const T=[3n,2n], one=[1n,1n];
// Independently sieve primes, mark prime powers and factor odd parts by SPF.
let sp=Array.from({length:B+2},(_,i)=>i);
for(let p=2;p*p<=B+1;p++)if(sp[p]===p)for(let j=p*p;j<=B+1;j+=p)if(sp[j]===j)sp[j]=p;
const pow=new Map();for(let p=3;p<=B;p+=2)if(sp[p]===p)for(let z=p;z<=B;z*=p)pow.set(z,p);
const tr=new Map();for(let z=3;z<=B;z+=2){if(!pow.has(z))continue;let mask=1n<<BigInt(pow.get(z)),f=rat(BigInt(z+1),BigInt(z)),ls=0n,good=true,n=z+1;
while(n%2===0)n/=2;
if(n===1)ls=mask;
while(n>1){let p=sp[n],c=1;while(n%p===0){c*=p;n/=p}let a=tr.get(c);if(!a||(mask&a.mask)!==0n){good=false;break}mask|=a.mask;ls|=a.ls;f=mul(f,a.f)}
if(good&&lt(f,T))tr.set(z,{mask,ls,f,z});}
const leafs=[3,7,31,127];let groups=leafs.map(p=>[...tr.values()].filter(a=>leafs.find(q=>(a.ls&(1n<<BigInt(q)))!==0n)===p));
let count=0,upper=[0n,1n];function walk(i,mask,f,k){if(i===groups.length){count++;let U=add(rat(BigInt(2*k),4095n),rat(8n,3n*8190n));let cap=mul(f,rat(U[1],U[1]-U[0]));if(lt(upper,cap))upper=cap;return}walk(i+1,mask,f,k);for(const a of groups[i])if((a.mask&mask)===0n&&lt(mul(f,a.f),T))walk(i+1,mask|a.mask,mul(f,a.f),k+1)}walk(0,0n,one,0);
assert(tr.size===69&&count===900&&upper[0]===412216197120n&&upper[1]===275119558853n);assert(lt(upper,[2997n,2000n]));assert(lt([2997n,2000n],[1024n,683n]));let H=2n**20n,U=add(rat(360n,H-1n),rat(77n,H+1n));assert(lt(add(upper,mul(T,U)),[1499n,1000n]));assert(lt([1499n,1000n],mul([2999n,2000n],[4096n,4097n])));console.log('trees',tr.size,'forests',count,'upper',upper.map(String).join('/'),'mixed_tail',U.map(String).join('/'),'PASS');
