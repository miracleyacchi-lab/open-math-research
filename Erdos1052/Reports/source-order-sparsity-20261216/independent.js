function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function primes(x){let out=[];for(let p=2n;p*p<=x;p+=(p===2n?1n:2n)){if(x%p===0n){out.push(p);while(x%p===0n)x/=p}}if(x>1n)out.push(x);return out}
function chk(x){if(!x)throw Error('check failed')}
let n=0, classes=0, quotients=0;
for(let b=2n;b<=8n;b++)for(let d=1n;d<=15n;d+=2n){let ps=primes(b**d+1n).filter(p=>p!==2n), groups=new Map();for(let p of ps){let k=1n;while(k<=d&&(d%k!==0n|| (b**k+1n)%p!==0n))k++;chk(k<=d);chk((p-1n)%(2n*k)===0n);let g=groups.get(k)||[];g.push(p);groups.set(k,g)}for(let [k,g] of groups){let P=1n;for(let j=0;j<g.length;j++){chk(g[j]>=2n*k*BigInt(j+1)+1n);P*=g[j]}chk((b**k+1n)%P===0n);classes++}n++}
for(let b=2n;b<=8n;b++)for(let r of [11n,13n,17n,19n,23n])for(let i=1n;i<=2n;i++){let prev=b**(r**(i-1n))+1n;let cur=b**(r**i)+1n;chk(cur%prev===0n);let q=cur/prev;chk(q>1n&&gcd(q,prev)===1n&&q%prev===r%prev);quotients++}
console.log(`PASS expressions=${n} order_classes=${classes} prime_power_quotients=${quotients}`)
