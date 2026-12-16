// Independent exact-product certificate: no logarithms or floating point comparisons.
const S=10n**12n;
const ceil=(n,d)=>(n+d-1n)/d;
function run(T,mode){
 const prime=new Uint8Array(T+2).fill(1);prime[0]=prime[1]=0;
 for(let p=2;p*p<=T+1;p++)if(prime[p])for(let k=p*p;k<=T+1;k+=p)prime[k]=0;
 const small=[];for(let p=3;p<=T;p+=2)if(prime[p])small.push(p);
 const C=new Map();
 for(const p of small){
  if(mode==='h2'&&[5,19,79].includes(p))continue;
  let v=p+1;while(v%2===0)v/=2;
  if(mode==='h2')while(v%5===0)v/=5;
  const cs=[];for(const q of small){if(q*q>v)break;while(v%q===0){cs.push(q);v/=q;}}
  if(v>1)cs.push(v);
  if(new Set(cs).size===cs.length&&cs.every(q=>C.has(q)))C.set(p,cs);
 }
 const ps=[...C.keys()],leaves=ps.filter(p=>C.get(p).length===0);
 let B=0n, lowerN, lowerD;
 if(mode==='h2'){
  B=ceil(5n*S,2n**60n)+ceil(5n*S,5n**31n);
  const primes=small.filter(p=>p<=1000).map(BigInt);
  for(let h=1n;h<=60n;h++)for(let w=0n;w<=30n;w++){
   const v=2n**h*5n**w;
   if(v>BigInt(T+1)&&primes.every(p=>(v-1n)%p!==0n))B+=ceil(4n*S,v);
  }
  lowerD=2n**16n*5n**8n;
  lowerN=2n*(lowerD-5n**8n-2n**16n);
 }else{
  let h=3n;while(2n**h-1n<=BigInt(T))h+=2n;
  B=ceil(8n*S,3n*(2n**h-2n))+ceil(4n*S,9999n);
  lowerD=2048n*10n**8n;
  lowerN=2n*(lowerD-10n**8n-2048n);
 }
 const tc=new Map();
 function tail(t){if(!tc.has(t))tc.set(t,B+leaves.filter(p=>p>t).reduce((v,p)=>v+ceil(2n*S,BigInt(p-1)),0n));return tc.get(t);}
 function cap(t,roots){return tail(t)+[...roots].reduce((v,p)=>v+ceil(2n*S,BigInt(Math.max(t,2*p-2))),0n);}
 // product of all omitted (1+1/p) is <=1/(1-sum 1/p) if sum<1.
 function possible(n,d,b){return b>=S||n*S*lowerD>=d*(S-b)*lowerN;}
 let nodes=0,survivors=0;let common=null;const suppliers=new Set();
 function rec(i,roots,n,d,sel){
  nodes++;if(n>2n*d)return;
  if(possible(n,d,cap(T,roots))){
   survivors++;
   if(mode==='moving'){
    if(![3,5,7].every(p=>sel.includes(p)))throw Error('missing core');
    if(![19,79].some(p=>sel.includes(p)&&C.get(p).includes(5)))throw Error('missing supplier');
    common=common===null?new Set(sel):new Set(sel.filter(p=>common.has(p)));
    for(const p of sel)if(C.get(p).includes(5))suppliers.add(p);
   }
  }
  for(let j=i;j<ps.length;j++){
   const p=ps[j];if(!possible(n,d,cap(p-1,roots)))break;
   const cs=C.get(p);if(!cs.every(q=>roots.has(q)))continue;
   const r=new Set(roots);for(const q of cs)r.delete(q);r.add(p);
   rec(j+1,r,n*BigInt(p+1),d*BigInt(p),sel.concat(p));
  }
 }
 rec(0,new Set(),1n,1n,[]);
 console.log(mode,'T',T,'candidates',ps.length,'tail_scaled',String(B),'nodes',nodes,'survivors',survivors);
 if(mode==='h2'&&survivors!==0)throw Error('surviving h2 prefix');
 if(mode==='moving'){
  if(!survivors)throw Error('no moving survivors');
  console.log('pure prefix intersection', [...common].sort((a,b)=>a-b),'suppliers of 5',[...suppliers].sort((a,b)=>a-b));
 }
}
run(100000,'h2');run(10000,'moving');
function order(q,p){let x=1n;for(let k=1;k<Number(p);k++){x=x*q%p;if(x===1n)return k;}throw Error('order');}
if(order(2n,19n)!==18||order(5n,19n)!==9||order(2n,79n)!==39||order(5n,79n)!==39)throw Error('source order');
console.log('source orders PASS');console.log('PASS');
