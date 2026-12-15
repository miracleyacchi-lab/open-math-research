// Independent inverse graph enumeration and BigInt finite-band/affine checks.
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
let graphs=0,edges=0;
for(const T0 of [[2],[2,5],[2,3,5],[2,7],[2,3,11]]){
 const T=T0.map(BigInt),P=T.reduce((a,b)=>a*b,1n);
 for(let d=1n;d<=80n;d++){
  if(gcd(d,P)!==1n)continue;graphs++;
  for(let z=1n;z<=d;z++){
   if(gcd(z,P)!==1n)continue;
   let t=d+z;for(const q of T)while(t%q===0n)t/=q;
   const m=(d+z)/t;
   if(t>d||m<2n)continue;
   if(gcd(t,P)!==1n||m*t-d!==z||m>2n*d)throw Error('inverse');
   edges++;
  }
 }
}
console.log('saturated_graphs',graphs,'edges',edges);
function prime(n){if(n<2n)return false;for(let j=2n;j*j<=n;j++)if(n%j===0n)return false;return true;}
let cases=0,nodes=0;
for(const p of [3n,7n,11n])for(let d=1n;d<=6n;d++)for(let z=1n;z<=d;z++){
 cases++;const todo=[[p,z]];
 while(todo.length){const [x,t]=todo.shift();nodes++;
  for(let y=1n;y<=d;y++)if((d+y)%t===0n){const m=(d+y)/t,q=m*x-1n;if(m>=2n&&prime(q))todo.push([q,y]);}
 }
}
console.log('finite_band_cases',cases,'nodes',nodes);
let count=0;
for(const p of [3n,5n,7n,11n,13n,17n,19n,23n])for(let u=2n;u<30n;u++){
 if(gcd(u,p)!==1n)continue;
 for(let v=1n;v<20n;v++){
  let x=0n,ok=false;
  for(let j=1n;j<=p;j++){x=((u*x-v)%p+p)%p;if(x===0n){ok=true;break;}}
  if(!ok)throw Error('affine');count++;
 }
}
console.log('affine_returns',count);
