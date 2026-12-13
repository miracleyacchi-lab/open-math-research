// Raw doubling with residue -1, independent of accelerated traversal.
function word(A){let x=A-1,i=0,pos=[];do{if(x%2)pos.push(i);x=2*x%A;i++}while(x!==A-1);let h=pos.map((v,j)=>(j+1<pos.length?pos[j+1]:pos[0]+i)-v);return [i,h]}
function ord(A){if(A===1)return 1;let x=2%A,k=1;while(x!==1){x=2*x%A;k++}return k}
function v5(n){let w=0;while(n%5===0){n/=5;w++}return w}
function mpow(a,b,m){let r=1n;for(let e=BigInt(b),x=BigInt(a)%m;e;e>>=1n,x=x*x%m)if(e&1n)r=r*x%m;return r}
function runOk(A,n,r){let m=BigInt(A.toString(2).length-1),s=((1n<<(m+BigInt(n)))/BigInt(A)).toString(2).padStart(n,'0');return s.split('0').slice(0,-1).every(x=>x.length%r===0)}
function step(p,h){return (([1,2,4,3][h%4]*p-1)%5+5)%5}
function assert(x){if(!x)throw Error('assertion')}
let c={moduli:0,odd_periods:0,even_all_odd:0,zero_drift:0,saturated:0,phase_tests:0,lift_tests:0,word_tests:0};
for(const A of [...Array.from({length:1250},(_,i)=>3+2*i),69905]){let [P,h]=word(A),t=h.length,m=A.toString(2).length-1;c.moduli++;assert(P===ord(A));if(P%2){c.odd_periods++;assert(h.some(x=>x%2===0))}if(A%3===0||P%2||h.some(x=>x%2===0))continue;c.even_all_odd++;assert(3*A<4*2**m);for(let n=1;n<=32;n++)assert(runOk(A,n,2));if(A%5)continue;let a=BigInt(A),B=(mpow(2,P,5n*a)-1n)/a,w=v5(A),T=A/5**w;assert(w<=1+v5(ord(T)));c.lift_tests++;if(B%5n===0n)c.zero_drift++;else c.saturated++;
 for(let i=0;i<t;i++)for(let p=1;p<=4;p++){c.phase_tests++;let r=p,ok=true;for(let j=0;j<t;j++){r=step(r,h[(i+j)%t]);if(r<1||r>3){ok=false;break}}if(!ok)continue;if(B%5n===0n&&r===p){assert(h.every(x=>x%4===1));assert(15*A<16*2**m);for(let n=1;n<=32;n++)assert(runOk(A,n,4))}if(B%5n!==0n&&A!==5){for(let j=0;j<t;j++){r=step(r,h[(i+j)%t]);if(r<1||r>3){ok=false;break}}assert(!ok)}}}
for(let n=1;n<=14;n++)for(let r of [2,4]){let N=0;for(let x=0;x<2**n;x++){const s=x.toString(2).padStart(n,'0');if(s.split('0').slice(0,-1).every(a=>a.length%r===0))N++;c.word_tests++}let [u,v]=r===2?[5n,3n]:[7n,5n];assert(BigInt(N)*v**BigInt(n)<=BigInt(r)*u**BigInt(n))}
console.log(JSON.stringify(c));
