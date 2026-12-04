// Independent BigInt audit; no dependencies. All tests are finite controls.
import assert from 'node:assert/strict';
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const strip=x=>{x=abs(x);assert(x>0n);for(const p of [2n,5n])while(x%p===0n)x/=p;return x};
const E=[[-4n,1n],[-1n,1n],[-1n,4n],[1n,5n],[1n,2n],[4n,5n],[5n,4n],[2n,1n],[5n,1n]];
const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
const ev=(a,x)=>a[0]*x[0]+a[1]*x[1];
let pairs=0,union=new Set(),controls=0,transform=0,word=0,wordUnits=0,sign=0;
for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
 const d=abs(det(E[i],E[j]));assert(d>0n&&2520n%d===0n&&d%3n===0n);union.add(Number(d));pairs++;
}
assert.deepEqual([...union].sort((a,b)=>a-b),[3,6,9,15,21,24]);
// Independent enumeration via signed sums of coprime smooth integers.
const smooth=new Set([1n]);for(let i=0n;2n**i<=500n;i++)for(let j=0n;2n**i*5n**j<=500n;j++)smooth.add(2n**i*5n**j);
const found=new Set();for(const v of smooth)for(const a of smooth)for(const sg of [1n,-1n]){
 const u=sg*a;if(u===v||gcd(u,v)!==1n)continue;controls++;
 if(smooth.has(abs(u-v)))found.add(`${u}/${v}`);
}
assert.deepEqual([...found].sort(),E.map(([u,v])=>`${u}/${v}`).sort());
// Arbitrarily varying integer linear-form coefficients via unimodular changes of basis.
for(let h=-50;h<=50;h++)for(const t of E)for(const rho of E){
 if(det(t,rho)===0n)continue;
 const k=BigInt(h);const L1=[1n,k],L2=[0n,1n],L3=[1n,k+1n];
 const x=[t[0]-k*(t[1]-t[0]),t[1]-t[0]];
 const L4=[rho[1]-rho[0],(rho[1]-rho[0])*k-rho[0]];
 assert(gcd(x[0],x[1])===1n);
 for(const L of [L1,L2,L3])assert(strip(ev(L,x))===1n);
 const fs=[L1,L2,L3,L4];for(let i=0;i<fs.length;i++)for(let j=i+1;j<fs.length;j++)assert(strip(det(fs[i],fs[j]))===1n);
 assert(ev(L4,x)===det(t,rho));assert([3n,9n,21n].includes(strip(ev(L4,x))));
 assert(det(L1,L2)*ev(L3,x)===det(L3,L2)*ev(L1,x)+det(L1,L3)*ev(L2,x));
 transform++;
}
function paths(M,U,depth){if(depth){for(const m of [2n,4n,10n,20n])paths(M*m,U*m+1n,depth-1);return;}
 assert(0n<U&&U<M&&U%2n===1n);word++;
 if(strip(U)===1n&&strip(M-U)===1n){assert(M===2n&&U===1n);wordUnits++;}}
for(let d=1;d<=6;d++)paths(1n,0n,d);
for(let a=1n;a<=20n;a++)for(let b=-20n;b<=20n;b++)if(b)for(let z=-20n;z<=20n;z++){
 // A=a, B=b, C=b^2/(2a). Test square completion without fractions.
 assert(8n*a*a*z*z+8n*a*b*z+4n*b*b===2n*((2n*a*z+b)**2n+b*b));sign++;
}
console.log(JSON.stringify({cross_pairs:pairs,cross_values:[...union].sort((a,b)=>a-b),unit_pair_controls:controls,unit_values:found.size,variable_coefficient_controls:transform,terminal_words:word,terminal_word_units:wordUnits,signed_completion_controls:sign},null,2));
