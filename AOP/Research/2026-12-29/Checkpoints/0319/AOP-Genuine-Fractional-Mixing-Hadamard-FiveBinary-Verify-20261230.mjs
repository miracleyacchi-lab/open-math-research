// One fixed true f1/Hadamard witness. No search or dimension sweep.
// Each z row is tensor_i (1,z_i); first radial is the true 00000 coordinate point.
import {createHash} from 'node:crypto';
const p=1009,D=5,N=32,r=26,k=13;
const mod=x=>(x%p+p)%p;
const pow=(v,e)=>{let u=1;for(;e;e>>=1,v=mod(v*v))if(e&1)u=mod(v*u);return u;};
const hash=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
function rref(A){
  A=A.map(row=>[...row]);const nc=A[0].length,piv=[];
  let i=0;
  for(let j=0;j<nc&&i<A.length;j++){
    let w=i;while(w<A.length&&!A[w][j])w++;
    if(w===A.length)continue;
    [A[i],A[w]]=[A[w],A[i]];
    const q=pow(A[i][j],p-2);
    for(let a=j;a<nc;a++)A[i][a]=mod(A[i][a]*q);
    for(let a=0;a<A.length;a++)if(a!==i&&A[a][j]){
      const c=A[a][j];for(let l=j;l<nc;l++)A[a][l]=mod(A[a][l]-c*A[i][l]);
    }
    piv.push(j);i++;
  }
  return {A,piv};
}
function kernel(A){
  const rr=rref(A),nc=A[0].length,free=[];
  for(let j=0;j<nc;j++)if(!rr.piv.includes(j))free.push(j);
  return free.map(f=>{const v=Array(nc).fill(0);v[f]=1;rr.piv.forEach((q,i)=>v[q]=mod(-rr.A[i][f]));return v;});
}
let z=362436069;
const marks=Array.from({length:r-1},()=>Array.from({length:D},()=>{
  z^=z<<13;z^=z>>>17;z^=z<<5;z>>>=0;return 1+z%997;
}));
if(hash(marks)!=='46beb61bc75a87637c83cfa80ad43879c25159e0d77cff5cba1ad58be3a98d98')throw new Error('fixed original factors mismatch');
function mon(v,j,l=-1){
  if(l>=0&&!(j>>l&1))return 0;
  let w=1;for(let a=0;a<D;a++)if((j>>a&1)&&a!==l)w=mod(w*v[a]);return w;
}
const A=[[1,...Array(N-1).fill(0)],...marks.map(v=>Array.from({length:N},(_,j)=>mon(v,j)))];
const K=kernel(A);
if(K.length!==6)throw new Error('actual radial rank');
const derivative=marks.slice(0,k).map(v=>Array.from({length:D},(_,l)=>K.map(n=>n.reduce((a,b,j)=>mod(a+b*mon(v,j,l)),0))));
const ns=derivative.map(kernel);
if(ns.some(h=>h.length!==1))throw new Error('actual normal dimensions');
const normals=ns.map(h=>K[0].map((_,a)=>h[0].reduce((u,b,i)=>mod(u+b*K[i][a]),0)));
const M=normals.map((n,i)=>n.slice(1).map((f,j)=>mod(f*A[i+1][j+1])));
if(hash(M)!=='501e832593efd281b25985e1689b3eb1c9433628d3d16c2f6622f9545383defc')throw new Error('Hadamard array mismatch');
const C=M.map(row=>row.slice(0,k));let det=1;const pivots=[];
for(let j=0;j<k;j++){
  let u=j;while(u<k&&!C[u][j])u++;
  if(u===k)throw new Error('fixed Hadamard minor singular');
  if(u!==j){[C[u],C[j]]=[C[j],C[u]];det=mod(-det);}
  const w=C[j][j],inv=pow(w,p-2);pivots.push(w);det=mod(det*w);
  for(let i=j+1;i<k;i++){const q=mod(C[i][j]*inv);for(let l=j;l<k;l++)C[i][l]=mod(C[i][l]-q*C[j][l]);}
}
if(det!==498)throw new Error('unexpected fixed determinant');
console.log(JSON.stringify({p,radialRank:N-K.length,radialPivots:rref(A).piv,
  normalDimensions:ns.map(v=>v.length),derivativePivots:derivative.map(T=>rref(T).piv),
  MRank:rref(M).piv.length,pivots,det,markHash:hash(marks),hadamardHash:hash(M)}));
