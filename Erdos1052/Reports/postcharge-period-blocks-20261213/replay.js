// Independent: full doubling orbit, wrapping bits and gaps, not accelerated states.
const assert=require('node:assert/strict');
function pow(a,n,m){let z=1n;for(let x=BigInt(n);x;x>>=1n,a=a*a%m)if(x&1n)z=z*a%m;return z}
function v5(a){let j=0;while(a%5===0){a/=5;j++}return j}
function order(a){if(a===1)return 1;let x=2%a,k=1;while(x!==1){x=2*x%a;k++}return k}
function run(w,p){for(const h of w){const u=[1,2,4,3][h%4];p=(u*p+4)%5;if(p===0||p===4)return -1}return p}
let cnt={words:0,cyclic_mixed_aa:0,moduli:0,odd_even_periods:0,positive_level_cases:0,postcharge_phases:0,repeatable_phases:0};
for(let t=1;t<=12;t++)for(let b=0;b<2**t;b++){
 let W=Array.from({length:t},(_,i)=>1+2*(b>>i&1));cnt.words++;
 if(W.includes(3)&&W.some((h,i)=>h===1&&W[(i+1)%t]===1)){
   cnt.cyclic_mixed_aa++;for(let p=1;p<5;p++)assert.equal(run(W.concat(W),p),-1)
 }
}
assert.deepEqual([1,2,3,4].filter(p=>run([1,1,1],p)!==-1),[1]);
const mods=Array.from({length:599},(_,i)=>3+2*i).concat([825,69905,3125,6875,5125]);
for(const A of mods){
 cnt.moduli++;let a=BigInt(A),x=A-2,k=1,st=[];
 do{if(x%2)st.push(k);x=2*x%A;k++}while(x!==A-2);
 let P=k-1, H=st.map((z,i)=>(st[i+1]??k)-z);
 assert.equal(order(A),P);
 if(A>=9){assert.deepEqual(H.slice(0,2),[1,1]);assert(H.length>=3)}
 if(A%3===0||P%2||H.some(h=>h%2===0))continue;
 cnt.odd_even_periods++;let w=v5(A),T=A/5**w;
 let C=(pow(2n,P,5n*a)-1n+5n*a)%(5n*a);assert.equal(C%a,0n);C=Number(C/a);
 if(w){cnt.positive_level_cases++;let b=1+v5(order(T));assert(w<=b);assert.equal(C===0,w<b)}
 for(let i=0;i<H.length;i++){
  let W=H.slice(i).concat(H.slice(0,i)),D=Number(pow(2n,st[i],5n))*C%5;
  let end=run(W,4);if(end>=0&&end===(4+D)%5){cnt.postcharge_phases++;if(w)assert.equal(w,1+v5(order(T)));assert.equal(run(A>=9?W.concat(W):W.concat(W,W),4),-1)}
  for(let p=1;p<5;p++)if(run(W,p)===(p+D)%5&&run(W.concat(W),p)===(p+2*D)%5){cnt.repeatable_phases++;if(A>=9){assert.equal(p,1);assert(W.every(h=>h%4===1));assert.equal(D,0)}}
 }
}
console.log(JSON.stringify(cnt));
