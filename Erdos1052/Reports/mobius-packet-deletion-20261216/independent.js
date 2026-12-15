const assert=(x)=>{if(!x)throw Error('check failed')};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const R=(a,b=1n)=>{let g=gcd(a,b);return [a/g,b/g]};
const mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]);
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
const eq=(a,b)=>cmp(a,b)===0n;
const ds=n=>Array.from({length:n},(_,i)=>i+1).filter(i=>n%i===0);
function primes(n){let r=[];for(let p=2;p<=n;p++)if(n%p===0){r.push(p);while(n%p===0)n/=p;}return r;}
const rad=n=>primes(n).reduce((a,b)=>a*b,1);
const mu=n=>rad(n)!==n?0:primes(n).length%2?-1:1;
const pow2=m=>2n**BigInt(m);
function packet(k,m){let f=R(1n);for(let s of ds(k)){let q=pow2(m*s),v=mu(k/s);if(v)f=mul(f,v>0?R(q+1n,q):R(q,q+1n));}return f;}
function norm(M){let d=1n;while(2n*d<=M)d*=2n;return R(M,d);}
assert(97*21>16*120);assert(5+16===21); // 1/3+16/15 = 21/15 = 7/5
let count=0;
for(let m of [2,3,4,5,8,16,36,64])for(let r of [1,3,5,7,11,15,21,33,35,105,165,385]){
 let q=pow2(m),f=packet(r,m);assert((cmp(f,R(1n))>0n)===(mu(r)>0));assert(cmp(f,R(q-1n,q))>0n&&cmp(f,R(q,q-1n))<0n);
 if(mu(r)<0)assert(cmp(R(f[1],f[0]),R(q,q-1n))<0n);else{let F=R(2n*f[1],f[0]);assert(cmp(F,R(3n,2n))>0n);if(m>=36)assert(cmp(F,R(2n*pow2(35)-1n,pow2(35)))>0n);}count++;
}console.log('normalization_envelopes',count);
count=0;
for(let G of [2,4,8,16])for(let d=1;d<100;d+=2){let z=pow2(G),Q=new Map(),total=1n;for(let k of ds(d)){
 let q=z**BigInt(k)+1n;for(let [j,v] of Q)if(k%j===0){assert(q%v===0n);q/=v;}Q.set(k,q);total*=q;
 let deg=G*Array.from({length:k},(_,i)=>i+1).filter(i=>gcd(BigInt(i),BigInt(k))===1n).length;assert(eq(R(q,pow2(deg)),packet(rad(k),G*k/rad(k))));count++;
}assert(total===z**BigInt(d)+1n);}console.log('packet_identities',count);
count=0;
for(let M=3;M<1000;M+=2){let x=8n*BigInt(M);for(let D of ds(M))if(D>1)for(let j=1;j<M.toString(2).length+3;j++){
 let s=R(BigInt(D),pow2(j));if(cmp(s,R(x-1n,x))>0n&&cmp(s,R(2n*x,x-1n))<0n){assert(cmp(s,R(1n))>0n&&cmp(s,R(2n))<0n&&eq(s,norm(BigInt(D))));count++;}}
}console.log('mixed_gap_cases',count);
let N=Array.from({length:121},(_,i)=>norm(5n**BigInt(i)));let records=[];count=0;
for(let X=1;X<=120;X++){let rec=N.slice(1,X).every(v=>cmp(N[X],v)<0n);if(rec)records.push(X);for(let w=1;w<X;w++){let z=mul(N[w],N[X-w]);if(eq(z,N[X]))assert(!rec);assert(eq(z,N[X])||eq(z,mul(R(2n),N[X])));count++;}}
console.log('no_carry_splits',count);console.log('5_charge_records_1_to_120',records.join(','));
