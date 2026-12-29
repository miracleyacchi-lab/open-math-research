import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
const payload=JSON.parse(readFileSync(new URL('./four-normal-bases.json',import.meta.url),'utf8'));
const p=1009n;
const mod=x=>((x%p)+p)%p;
function det(M){
 const A=M.map(r=>r.map(BigInt));const n=A.length;
 assert(A.every(r=>r.length===n));let den=1n,sign=1n;
 for(let j=0;j<n-1;j++){
  let k=j;while(k<n&&A[k][j]===0n)k++;
  if(k===n)return 0n;
  if(k!==j){[A[k],A[j]]=[A[j],A[k]];sign=-sign;}
  const pivot=A[j][j];
  for(let i=j+1;i<n;i++){
   for(let l=j+1;l<n;l++){
    const v=A[i][l]*pivot-A[i][j]*A[j][l];
    assert.equal(v%den,0n);
    A[i][l]=v/den;
   }
   A[i][j]=0n;
  }
  den=pivot;
 }
 return n?sign*A[n-1][n-1]:1n;
}
assert.equal(payload.prime,Number(p));
assert.deepEqual(payload.records.map(z=>[z.a,z.b,z.r,z.q]),[[4,4,8,2],[5,6,18,3]]);
for(const f of payload.records){
 const {a,b,r,q}=f,t=r-4;
 assert.equal(a+b-2,3*q);assert.equal(a*b-r,4*q);
 const cells=[];for(let i=0;i<a;i++)for(let j=0;j<b;j++)if(i!==j||i>=4)cells.push([i,j]);
 assert.deepEqual(f.cells,cells);
 assert.equal(f.x.length,t);assert.equal(f.y.length,t);
 for(const u of f.x)assert.equal(u.length,a);
 for(const v of f.y)assert.equal(v.length,b);
 const S=f.x.map((x,l)=>cells.map(([i,j])=>BigInt(x[i])*BigInt(f.y[l][j])));
 assert.equal(new Set(f.rp).size,t);
 const Rdet=det(S.map(row=>f.rp.map(j=>row[j])));
 assert.equal(String(Rdet),f.scalarMinorDet);
 assert.equal(Number(mod(Rdet)),f.scalarMinorMod1009);
 assert.notEqual(mod(Rdet),0n);
 const N=[];let k=0;
 for(let i=0;i<4;i++){
  const I=cells.flatMap(([l,m],k)=>l!==i&&m!==i?[k]:[]),piv=f.normalPivots[i],free=f.normalFreelists[i];
  assert.equal(piv.length,t);assert.equal(free.length,q);
  assert.deepEqual([...piv,...free].toSorted((a,b)=>a-b),I);
  const edet=det(S.map(row=>piv.map(j=>row[j])));
  assert.equal(String(edet),f.normalMinorDet[i]);assert.equal(Number(mod(edet)),f.normalMinorMod1009[i]);assert.notEqual(mod(edet),0n);
  for(const f0 of free){
   const v=f.kernelRows[k++].map(BigInt);
   assert.equal(v.length,cells.length);assert(v.every(z=>0n<=z&&z<p));
   assert(v.every((z,h)=>I.includes(h)||z===0n));
   for(const j of free)assert.equal(v[j],j===f0?1n:0n);
   for(const line of S)assert.equal(mod(line.reduce((s,x,l)=>s+x*v[l],0n)),0n);
   N.push(v);
  }
 }
 assert.equal(k,f.kernelRows.length);assert.equal(k,4*q);
 assert.equal(new Set(f.spanPivotColumns).size,k);
 const ndet=det(N.map(row=>f.spanPivotColumns.map(j=>row[j])));
 assert.equal(Number(mod(ndet)),f.stackedMinorMod1009);
 assert.notEqual(mod(ndet),0n);
 console.log([a,b,r,q,'scalar',Number(mod(Rdet)),'normal',...f.normalMinorMod1009,'span',Number(mod(ndet))].join(' '));
}
