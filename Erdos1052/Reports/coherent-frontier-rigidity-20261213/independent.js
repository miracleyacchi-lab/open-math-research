'use strict';
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const lcm=(a,b)=>a/gcd(a,b)*b;
const prime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true};
const primepowers=n=>{let f=[];for(let q=2;q*q<=n;q++)if(n%q===0){let p=1;while(n%q===0){p*=q;n/=q}f.push(p)}if(n>1)f.push(n);return f};
const ord=m=>{let x=2%m,k=1;while(x!==1){x=(2*x)%m;k++}return k};
const v2=n=>{let k=0;while(n%2===0){n/=2;k++}return k};
const modpow=(a,b,m)=>{let x=1n;for(a%=m;b;b>>=1n,a=a*a%m)if(b&1n)x=x*a%m;return x};
const check=(x)=>{if(!x)throw Error('failed assertion')};
const count={aligned:0,coherent:0,divisibility:0,fermat_words:0,moduli:0,quotients:0,screen_primes:0,states:0};
for(let A=3;A<1500;A+=2){
  let P=ord(A), orders=primepowers(A).map(ord), vals=orders.map(v2);
  let coherent=vals[0]>0&&vals.every(v=>v===vals[0]);
  check(coherent===(P%2===0&&modpow(2n,BigInt(P/2),BigInt(A))===BigInt(A-1)));
  // Raw unaccelerated doubling, recording only odd residues.
  let x=A-2,odd=0,sawOne=false;
  for(let k=0;k<P;k++){if(x%2){odd++;sawOne||=x===1}x=2*x%A}
  check(x===A-2&&sawOne===coherent);
  count.moduli++;count.coherent+=Number(coherent);count.states+=odd;
}
for(let d=1;d<=64;d++){
  const X=1n<<BigInt(d),A=X+1n;
  let x=1n,word=[],gap=0;
  for(let i=0;i<2*d;i++){x=2n*x%A;gap++;if(x&1n){word.push(gap);gap=0}}
  check(x===1n&&word.length===d&&word[0]===d+1&&word.slice(1).every(h=>h===1));
  count.fermat_words++;
  for(let t=3;t<30;t+=2){
    let Q=0n;for(let j=0;j<t;j++)Q+=(j%2?-1n:1n)*X**BigInt(j);
    check(Q*A===X**BigInt(t)+1n);
    if(!prime(t)){let r=2;while(t%r)r++;let f=(X**BigInt(r)+1n)/A;check(f>1n&&Q>f&&Q%f===0n)}
    for(let r=3;r<=d;r+=2)if(prime(r)&&d%r===0&&r!==t&&prime(t)){
      let Y=1n<<BigInt(d/r),f=(Y**BigInt(t)+1n)/(Y+1n);check(f>1n&&Q>f&&Q%f===0n)
    }
    let p=Q;
    for(let j=0;j<word.length;j++){p=(p<<BigInt(word[j]))-1n;check(p===1n+(X*Q-1n)*(1n<<BigInt(j+1)))}
    check(p*A===X**BigInt(t+2)+1n);count.quotients++;
    if(d>=16&&(d&(d-1))===0){for(const [q,div] of [[11,5],[13,3]])if((t+1)%div){let found=false;for(let j=1;j<q;j++)if((1n+(X*Q-1n)*(1n<<BigInt(j)))%BigInt(q)===0n)found=true;check(found)}count.aligned++}
  }
}
for(let t of [3,5,7,11,13,17,19])for(let r of [3,5,7,11,13])if(t!==r)for(let b of [2n,4n,8n,16n]){let f=(b**BigInt(t)+1n)/(b+1n),g=(b**BigInt(r*t)+1n)/(b**BigInt(r)+1n);check(g%f===0n&&g>f&&f>1n);count.divisibility++}
check(1+2*(16*241-1)===11*701&&65281===97*673&&205===5*41);
let D=1n;for(let q=3;q<=1024;q+=2)if(prime(q)&&ord(q)===q-1){let m=BigInt((q-1)/2**v2(q-1));D=lcm(D,m);count.screen_primes++}
console.log(JSON.stringify(count));console.log('screen_lcm',D.toString());
