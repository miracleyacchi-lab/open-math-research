import assert from 'node:assert/strict';
function strip(n){let h=0,w=0;while(n%2n===0n){n/=2n;h++}while(n%5n===0n){n/=5n;w++}return [n,h,w]}
function chain(n,split,parts){const [r]=strip(n);let todo=[r],P=new Set();while(todo.length){let p=todo.pop();if(p===1n)continue;if(p===split){assert.equal(parts[0]*parts[1],p);todo.push(...parts);continue;}assert(p%2n===1n&&p%5n!==0n&&!P.has(p));P.add(p);todo.push(strip(p+1n)[0]);}return P;}
const e=44n;let a=232n;const P=chain(2n**a+1n,6646139979n,[19n,349796841n]);const Q=chain(5n**e+1n,827180613n,[21n,39389553n]);assert.equal(P.size,76);assert.equal(Q.size,41);const all=new Set([...P,...Q]);assert.equal(all.size,117);
const product=(xs)=>xs.reduce((u,v)=>u*v,1n);let out=[];
for(let j=0;j<3;j++){
 const L=[...all];assert.equal((2n**a+1n)*(5n**e+1n)*product(L.map(p=>p+1n)),2n**(a+1n)*5n**e*product(L));
 const c=2n**a-1n;const R=[];let c11=0;for(let i=1n;i<=a;i++){const p=1n+2n**i*c;assert(!all.has(p));assert.equal(p%15n,1n);if(p%11n===0n)c11++;R.push(p)}
 assert.equal((2n**a+1n)*R.at(-1),2n**(3n*a)+1n);assert.equal(R[0]+1n,2n**(a+1n));for(let i=1;i<R.length;i++)assert.equal(R[i]+1n,2n*R[i-1]);
 assert(c11>=Number(a/10n));out.push({a:Number(a),e:Number(e),labels:L.length,nextPaddingMultiples11:c11});for(const p of R)all.add(p);a*=3n;
}
const D=[5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38];assert(D.every(d=>Number(e)%(2*d)!==d));assert(e>=41n&&e%8n!==0n&&[11497n,18013n,11071n].every(l=>e%l!==0n));
console.log(JSON.stringify({directProducts:out,eFilters:true,dyadicFilterFailsAt:3},null,2));
