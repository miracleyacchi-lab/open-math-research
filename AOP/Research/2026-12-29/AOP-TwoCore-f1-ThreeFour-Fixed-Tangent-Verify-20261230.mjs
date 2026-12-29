// One literal integer 3×4×5 tangent-rank witness at six points. No search.
// Run: node AOP-TwoCore-f1-ThreeFour-Fixed-Tangent-Verify-20261230.mjs
import { createHash } from 'node:crypto';
const x=[[1,3,5],[1,11,2],[1,7,19],[1,17,13],[1,23,31],[1,29,37]];
const y=[[1,2,3,7],[1,5,17,4],[1,23,8,3],[1,13,7,37],[1,19,41,5],[1,29,31,11]];
const z=[[1,17,5,11,29],[1,19,31,13,37],[1,3,41,23,7],[1,43,2,47,5],[1,53,61,17,67],[1,71,73,79,83]];
const p=1009;
const mod=x=>((x%p)+p)%p;
const power=(v,e)=>{let out=1; for(;e;e>>=1,v=mod(v*v)) if(e&1)out=mod(out*v);return out;};
const A=[];
for(let i=0;i<3;i++) for(let j=0;j<4;j++) for(let k=0;k<5;k++){
  const row=[];
  for(let l=0;l<6;l++){
    for(let d=0;d<3;d++) row.push(i===d?mod(y[l][j]*z[l][k]):0);
    for(let d=1;d<4;d++) row.push(j===d?mod(x[l][i]*z[l][k]):0);
    for(let d=1;d<5;d++) row.push(k===d?mod(x[l][i]*y[l][j]):0);
  }
  A.push(row);
}
const matrixSha=createHash('sha256').update(JSON.stringify(A)).digest('hex');
if(matrixSha!=='d4b59510449de33ee77849b814afb4ebcae9b894815bb5234b2190962716746c') throw new Error('unexpected fixed matrix');
let det=1, rank=0;
const pivots=[];
for(let j=0;j<60;j++){
  let t=rank; while(t<60 && A[t][j]===0) t++;
  if(t===60) continue;
  if(t!==rank){[A[rank],A[t]]=[A[t],A[rank]];det=mod(-det);}
  const v=A[rank][j], inv=power(v,p-2);
  det=mod(det*v);pivots.push(v);
  for(let i=rank+1;i<60;i++){
    const q=mod(inv*A[i][j]);
    for(let k=j;k<60;k++)A[i][k]=mod(A[i][k]-q*A[rank][k]);
  }
  rank++;
}
if(rank!==60 || det!==102)throw new Error('expected 60-dimensional tangent span not obtained');
const expected=[1,1,1,1,1,1,2,2,2,2,997,2,2,327,577,1001,680,816,971,6,928,218,218,898,83,997,817,411,927,529,384,760,495,934,706,28,176,20,853,771,441,437,507,400,472,214,472,608,32,814,403,584,594,34,149,702,1005,158,562,484];
if(JSON.stringify(expected)!==JSON.stringify(pivots))throw new Error('pivot trace mismatch');
console.log(JSON.stringify({prime:p,rank,det,matrixSha,pivots}));
