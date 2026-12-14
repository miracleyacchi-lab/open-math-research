// Independent exact regression: Mobius numerator/denominator, low-polynomial subtraction,
// direct affine row formula; no primality claim for virtual rows.
const primes=[3,5,7,11,13], hubs=[5n,17n,257n,65537n], C={};
const hit=k=>C[k]=(C[k]||0)+1;
const ck=(p)=>{if(!p)throw Error('arithmetic assertion')};
const pop=n=>{let s=0;while(n){s+=n&1;n>>=1}return s};
const product=(a)=>a.reduce((x,y)=>x*y,1);
const xpow=(x,k)=>x**BigInt(k);
function mob(ps,x){let A=1n,B=1n;for(let i=0;i<(1<<ps.length);i++){let c=product(ps.filter((p,k)=>i&(1<<k))),z=xpow(x,c)+1n;if((ps.length-pop(i))%2)B*=z;else A*=z}ck(A%B===0n);return A/B}
function mod(n,m){return (n%m+m)%m}
function val(n){let h=0;ck(n>0n);while(n%2n===0n){n/=2n;h++}return h}
function series(x,t){let z=0n;for(let i=t-1;i>=0;i--)z=1n-x*z;return z}
function block(f,x,s){ck(f>1n && val(f-1n)===s);let p=0n;for(let i=0;i<s;i++){p=1n+((f-1n)>>BigInt(i));ck(p%3n===1n);for(const r of hubs)if(x%r===1n)ck((p+1n)%r===2n);if(i+1<s)ck((p+1n)%4n===2n);hit('rows')}return p+1n}
function plus(f,x,s){const v=block(f,x,s);ck(v%8n===4n&&(v/4n)%3n===2n);hit('positive')}
function strip(f,x,m){const v=block(f,x,m);ck(val(v)===m+1);const z=v/(2n*x);ck(z>0n&&z*x*x===f+x-1n&&z%3n===1n);for(const r of hubs)if(x%r===1n)ck(z%r===1n);hit('strips');return z}
for(let mask=0;mask<32;mask++){const ps=primes.filter((p,k)=>mask&(1<<k)),r=ps.length;if(r<2)continue;for(const m of [4,8,12,16]){let x=1n<<BigInt(m),F=mob(ps,x),f=F;if(!(r%2)){ck(F%(x*x)===1n+x);plus(F,x,m)}else{let [q,t]=ps,J=(q-1)/2;ck(mod(F,xpow(x,t+1))===mod(series(x,q)+xpow(x,t),xpow(x,t+1)));for(let j=0;j<J;j++){f=strip(f,x,m);ck(f>1n&&f*xpow(x,2*(j+1))===F-series(x,2*(j+1)))}let s=m*(t-q+1);ck(f%((1n<<BigInt(s))*x)===1n+(1n<<BigInt(s)));plus(f,x,s)}hit('mixed_packets')}}
for(const q of primes)for(const b of [4,8,16])for(const j of [1,2]){const m=b*q**(j-1),x=1n<<BigInt(m);let f=mob([q],x);for(let t=q;t>3;t-=2){f=strip(f,x,m);ck(f===series(x,t-2))}ck(f===series(x,3)&&block(f,x,m)===2n*x);const r=BigInt(m===4?11:m===8?13:m%5?11:13);let w=1n,found=false,seen=new Set();for(let k=1;k<=m;k++){w=w*2n%r;seen.add(w.toString());if((1n+w*(x-1n))%r===0n){ck(1n+(1n<<BigInt(k))*(x-1n)>r);found=true;break}}ck(found);hit('prime_power_packets');hit('composite_witnesses')}
for(const b of [4,8,16,32,64]){let x=1n<<BigInt(b),p=x+1n;ck(p%3n===2n&&val(p+1n)===1&&(p+1n)/2n>3n);for(const r of hubs)if(x%r===1n)ck((p+1n)%r===3n);hit('base')}
console.log(JSON.stringify(Object.fromEntries(Object.entries(C).sort())));
