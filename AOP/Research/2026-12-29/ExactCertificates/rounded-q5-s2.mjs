
const p=1009;
const m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0));
function inv(x){let y=1,n=p-2;for(;n;n>>=1){if(n&1)y=m(y*x);x=m(x*x);}return y}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],row=0;for(let col=0;col<n&&row<A.length;col++){let k=row;while(k<A.length&&!A[k][col])k++;if(k===A.length)continue;[A[row],A[k]]=[A[k],A[row]];let f=inv(A[row][col]);for(let j=col;j<n;j++)A[row][j]=m(f*A[row][j]);for(let i=0;i<A.length;i++)if(i!==row&&A[i][col]){let v=A[i][col];for(let j=col;j<n;j++)A[i][j]=m(A[i][j]-v*A[row][j]);}P.push(col);row++;}return [A,P]}
function nulls(A,n){let [R,P]=rr(A,n);return Array.from({length:n},(_,j)=>j).filter(j=>!P.includes(j)).map(j=>{let z=Array(n).fill(0);z[j]=1;P.forEach((h,i)=>z[h]=m(-R[i][j]));return z;})}
function solve(A,b,n){let [R,P]=rr(A.map((x,i)=>x.concat([b[i]])),n+1);if(P.includes(n))throw Error("inconsistent");let z=Array(n).fill(0);P.forEach((j,i)=>z[j]=R[i][n]);return z}
const rank=(A,n)=>rr(A,n)[1].length, transpose=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const lin=(u,V)=>V[0].map((_,j)=>m(V.reduce((s,r,i)=>s+u[i]*r[j],0)));
const e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
const kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));
function verify(cond,msg){if(!cond)throw Error(msg)}
let seed=20261229;const rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return 1+(seed%23);};
const a0=6,b=16,k=5,q=5,s=2,r0=71,a=8,r=101;
const X=Array.from({length:r0},()=>Array.from({length:a0},rand)),Y=Array.from({length:r0},()=>Array.from({length:b},rand));
const source=[[0,1,2,3,4,5],[6,7,8,9,10,11]];
const recv=[[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26]];
const poles=[0,1,2,6,7,8],w=Array.from({length:b},rand);
const scalar=(X,Y)=>X.map((x,i)=>kron(x,Y[i]));
function normal(V,x,y){
 let a=x.length,b=y.length;
 const eqs=[...Array.from({length:a},(_,i)=>kron(e(a,i),y)),...Array.from({length:b},(_,j)=>kron(x,e(b,j)))];
 return nulls(eqs.map(z=>V.map(F=>dot(z,F))),V.length);
}
const V0=nulls(scalar(X,Y),a0*b);verify(V0.length===25,'old scalar');
const N0=Array.from({length:27},(_,i)=>normal(V0,X[i],Y[i]));
verify(N0.every(x=>x.length===5),"old normal rank");
const Z0=source.map(B=>nulls(transpose(B.flatMap(i=>N0[i])),(k+1)*q));verify(Z0.every(x=>x.length===q),'old relation');
const yBasis0=[w,...poles.map(i=>Y[i].map((y,j)=>m(y-w[j])))];
const chiNull=nulls(yBasis0,b);verify(chiNull.length===b-7,"chi directions");
let chi0=lin(chiNull.map(rand),chiNull);verify(Y.every((y,i)=>poles.includes(i)?dot(y,chi0)===0:dot(y,chi0)!==0),'chi0');
let iF=chi0.findIndex(x=>x!==0);
const f0=e(b,iF).map(x=>m(x*inv(chi0[iF])));
let chi1=Array.from({length:b},rand);chi1[iF]=0;verify(poles.every(i=>dot(chi1,Y[i])!==0),'chi1');
let wb=[...yBasis0];for(let i=0;i<b&&wb.length<b-1;i++){const w=e(b,i).map((x,j)=>m(x-chi0[i]*f0[j]));if(rank([...wb,w],b)>wb.length)wb.push(w)}
verify(wb.length===b-1,'basis');
const pdes=[
 [[1,0,0,0,0],[0,1,0,0,0]],
 [[0,0,1,0,0],[0,0,0,0,0]],
 [[0,0,0,1,0],[0,0,0,0,1]],
 [[0,0,0,0,0],[1,0,0,0,0]],
 [[0,1,0,0,0],[0,0,1,0,0]],
 [[0,0,0,1,0],[0,0,0,0,1]]
];
const vs=poles.map((label,n)=>{
 const block=n<3?0:1, i=source[block].indexOf(label);
 const E=Z0[block].map(z=>{const nvec=lin(z.slice(i*q,(i+1)*q),N0[label]);const F=lin(nvec,V0);return Array.from({length:a0},(_,j)=>dot(F,kron(e(a0,j),w)));});
 verify(rank(E,a0)===q,'old evaluation injective');
 return pdes[n].map(row=>solve(E,row.map(x=>m(x*dot(chi1,Y[label]))),a0));
});
function doTau(tau){
 let chi=chi0.map((x,i)=>m(x+tau*chi1[i])); if(Y.some(y=>!dot(chi,y)))return {tau,skip:'pole0'};
 const W=wb.map(row=>row.map((x,j)=>m(x-dot(chi,row)*f0[j]))), x1=X.map(x=>x.concat([0,0])),y1=[...Y];
 for(let i=0;i<s;i++)for(let j=0;j<b-1;j++){const v=j>0&&j<=poles.length?vs[j-1][i]:Array(a0).fill(0);x1.push(v.map(z=>m(-z)).concat(e(s,i)));y1.push(W[j]);}
 verify(x1.length===r,'new marks');
 const V=nulls(scalar(x1,y1),a*b);verify(V.length===27,'new scalar rank');
 const N=Array.from({length:27},(_,i)=>normal(V,x1[i],y1[i]));verify(N.every(x=>x.length===5),'new normal dims');
 const R=source.map(B=>nulls(transpose(B.flatMap(i=>N[i])),(k+1)*q));
 const C=recv.map(A=>nulls(A.flatMap(i=>N[i]),V.length));
 if(R.some(z=>z.length!==3)||C.some(z=>z.length!==2))return {tau,R:R.map(z=>z.length),C:C.map(z=>z.length),skip:'group ranks'};
 const edges=[[[0,0],[1,1]],[[1,6],[2,7]]];
 const M=R.flatMap((rows,beta)=>rows.map(z=>{
  const out=Array(6).fill(0);
  for(const [alpha,i] of edges[beta]){
   const idx=source[beta].indexOf(i);
   const F=lin(z.slice(idx*q,(idx+1)*q),N[i]);
   C[alpha].forEach((l,j)=>out[2*alpha+j]=dot(l,F));
  }
  return out;
 }));
 return {tau,scalar:r,normals:N.map(z=>z.length),relations:R.map(z=>z.length),quotients:C.map(z=>z.length),transfer:M,rank:rank(M,6)};
}
const result=[];for(let tau=1;tau<=3;tau++)result.push(doTau(tau));

console.log(JSON.stringify(result,null,2));
