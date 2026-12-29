// Two fixed true inner normal block witnesses, not a dimension or seed search.
// Run: node AOP-Inner-ResidueTwo-Fixed-Actual-Block-Seeds-Verify-20261230.mjs
import {createHash} from 'node:crypto';
const p=1009;
const mod=x=>(x%p+p)%p;
const pow=(a,e)=>{let u=1;for(;e;e>>=1,a=mod(a*a))if(e&1)u=mod(a*u);return u;};
const hash=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
function rref(A) {
  A=A.map(r=>[...r]);
  const n=A[0].length,piv=[];
  let i=0;
  for(let j=0;j<n&&i<A.length;j++) {
    let w=i;while(w<A.length&&!A[w][j])w++;
    if(w===A.length)continue;
    [A[i],A[w]]=[A[w],A[i]];
    const q=pow(A[i][j],p-2);
    for(let k=j;k<n;k++)A[i][k]=mod(A[i][k]*q);
    for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]) {
      const c=A[k][j];for(let l=j;l<n;l++)A[k][l]=mod(A[k][l]-c*A[i][l]);
    }
    piv.push(j);i++;
  }
  return {A,piv};
}
function kernel(A) {
  const rr=rref(A),n=A[0].length,free=[];
  for(let j=0;j<n;j++)if(!rr.piv.includes(j))free.push(j);
  return free.map(f=>{const v=Array(n).fill(0);v[f]=1;rr.piv.forEach((q,i)=>v[q]=mod(-rr.A[i][f]));return v;});
}
function determinant(A) {
  A=A.map(r=>[...r]);
  let out=1;const pivots=[];
  for(let j=0;j<A.length;j++){
    let u=j;while(u<A.length&&!A[u][j])u++;
    if(u===A.length)return {det:0,pivots};
    if(u!==j){[A[u],A[j]]=[A[j],A[u]];out=mod(-out);}
    const v=A[j][j],q=pow(v,p-2);pivots.push(v);out=mod(v*out);
    for(let i=j+1;i<A.length;i++){const d=mod(A[i][j]*q);for(let k=j;k<A.length;k++)A[i][k]=mod(A[i][k]-d*A[j][k]);}
  }
  return {det:out,pivots};
}
function verify(D,marks,k,expDet,expMarkHash,expRadialHash){
  const N=1<<D;
  function mon(z,j,l=-1){
    if(l>=0&&!(j>>l&1))return 0;
    let v=1;for(let i=0;i<D;i++)if((j>>i&1)&&l!==i)v=mod(v*z[i]);return v;
  }
  const radial=marks.map(z=>Array.from({length:N},(_,j)=>mon(z,j)));
  const markHash=hash(marks),radialHash=hash(radial);
  if(markHash!==expMarkHash||radialHash!==expRadialHash)throw new Error('fixed witness mismatch');
  const K=kernel(radial);
  if(K.length!==D+2||N-K.length!==marks.length)throw new Error('radial rank');
  const derivatives=marks.slice(0,k).map(z=>Array.from({length:D},(_,l)=>K.map(q=>q.reduce((a,v,j)=>mod(a+v*mon(z,j,l)),0))));
  const blocks=derivatives.map(kernel);
  if(blocks.some(h=>h.length!==2))throw new Error('normal dimension');
  const H=blocks.flat();
  const {det,pivots}=determinant(H);
  if(H.length!==D+2||det!==expDet)throw new Error('block directness');
  return {D,N,labels:marks.length,p,k,radialRank:N-K.length,radialPivotColumns:rref(radial).piv,
    derivativePivotColumns:derivatives.map(B=>rref(B).piv),normalBlocks:blocks,det,pivots,markHash,radialHash};
}
const literalFour = [[2,3,5,7],[11,13,17,19],[23,29,31,37],[3,17,23,5],[7,11,19,13],[13,29,37,2],[17,2,7,31],[19,5,3,23],[29,7,13,11],[31,37,11,17]];
let z=2463534242;
const fixedSix = Array.from({length:56},()=>Array.from({length:6},()=>{
 z^=z<<13;z^=z>>>17;z^=z<<5;z>>>=0;return 1+z%997;
}));
console.log(JSON.stringify(verify(4,literalFour,3,761,'b4011f086fbc00bc59c415f379019a22927930837bd8ed6ff6287531e69e04e6','497d3e44b77361bf2bfa59d2efe99e7171d8990bfadbf4b048e7c4096991ea9b')));
console.log(JSON.stringify(verify(6,fixedSix,4,263,'49df50be1802ddb204982bbc9fc0eea250b274c317bee41d7906e587d5ff488b','d60d1e515d0ee5aa250d7594df8572e41438b6aeb42da367f2a638c3b1b436b8')));
