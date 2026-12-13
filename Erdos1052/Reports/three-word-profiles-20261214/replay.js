'use strict';
const counts={words:0,valuations:0,maps:0,rank:0,UPN:0};
function* words(n,a){if(n===0){yield [];return;}for(const w of words(n-1,a))for(const x of a)yield [...w,x];}
function fac(w,k){let s=new Set();for(let i=w.length-k;i>=0;i--)s.add(w.slice(i,i+k).join(','));return s;}
function assert(x){if(!x)throw Error('failed');}
for(let n=0;n<8;n++)for(const w of words(n,[0,1,2]))for(let k=1;k<=Math.max(1,n);k++){
 let f=fac(w,k),a=new Set(w).size;assert(a<=Math.max(k-1,k*f.size));if(f.size<=k)assert(a<=k*k);
 for(let i=n;i>=0;i--)for(const s of fac(w.slice(i),k))assert(f.has(s));counts.words++;
}
for(let n=1;n<8;n++)for(const v of words(n,[0,1,2])){
 if(v.every(x=>!x))continue;let z=[0,...v,...Array(n).fill(0)],w=z.slice(1).map((x,i)=>x-z[i]),L=z.findLastIndex(x=>x>0)+1;
 assert(w[L-1]<0&&w.slice(L).every(x=>x===0));let key=w.slice(0,L).join(',');for(let i=1;i+L<=w.length;i++)assert(w.slice(i,i+L).join(',')!==key);counts.valuations++;
}
for(const p of [3,5,7,11])for(const w of words(4,Array.from({length:p-1},(_,i)=>i+1))){
 // Independently evaluate the whole permutation on all field elements.
 let a=Array.from({length:p},(_,i)=>i),keys=[a.join(',')],ok=true;
 for(const m of w){a=a.map(x=>(m*x+p-1)%p);if(a[0]===0){ok=false;break;}keys.push(a.join(','));}
 if(!ok)continue;let L=Math.max(...[...new Set(keys)].map(k=>keys.indexOf(k)));assert(L>=1);
 for(let i=1;i+L<=w.length;i++)assert(w.slice(i,i+L).join(',')!==w.slice(0,L).join(','));counts.maps++;
}
for(const primes of [[2],[5],[2,5],[7,11],[2,3,5]]){let a=[1n];for(const p of primes)a=a.flatMap(x=>Array.from({length:8},(_,e)=>x*BigInt(p)**BigInt(e)));let s=[...new Set(a)];for(let T=1;T<1000;T++){assert(s.filter(x=>x<=BigInt(T)).length<=T.toString(2).length**primes.length);counts.rank++;}}
for(const c of [[2,3],[4,3,5],[2,9,5],[64,3,5,7,13],[2**18,3,5**4,7,11,13,19,37,79,109,157,313]]){assert(c.reduce((z,t)=>z*BigInt(t+1),1n)===2n*c.reduce((z,t)=>z*BigInt(t),1n));counts.UPN++;}
console.log(JSON.stringify(counts));
