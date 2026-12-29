// Six exceptional widths in (4,d,d+4), true marked floor tangent rank, fixed seed.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));


function make(dims,r,seed) {
 let z=seed;const next=()=>{z=(z*48271)%2147483647;return z%p};
 return Array.from({length:r},()=>dims.map(n=>Array.from({length:n},next)));
}
function trueRows(points) {
 const dims=points[0].map(u=>u.length);
 return points.flatMap(point=>dims.flatMap((size,k)=>Array.from({length:size},(_,i)=>{
  const Q=point.map((u,j)=>j===k?e(size,i):u);
  return Int32Array.from(kron(kron(Q[0],Q[1]),Q[2]));
 })));
}
function pivotsForward(A,n){
 const P=[];let i=0;
 for(let j=0;j<n&&i<A.length;j++){
  let k=i;while(k<A.length&&!A[k][j])k++;
  if(k===A.length)continue;
  [A[i],A[k]]=[A[k],A[i]];const S=A[i],iv=inv(S[j]);
  for(let l=j;l<n;l++)S[l]=(S[l]*iv)%p;
  for(let h=i+1;h<A.length;h++){const R=A[h],a=R[j];if(a===0)continue;R[j]=0;
   for(let l=j+1;l<n;l++)R[l]=(R[l]+p*p-a*S[l])%p;
  }
  P.push(j);i++;
 }
 return P;
}
const cases=[];
for(const d of [4,5,6,7,11,12]){
 const dims=[4,d,d+4], ambient=4*d*(d+4),P=dims.reduce((a,x)=>a+x,0)-2,r=Math.floor(ambient/P);
 if(r!==2*d+1)throw Error("floor formula "+d);
 const factors=make(dims,r,17); if(factors.some(x=>x.some(u=>u.every(v=>v===0))))throw Error("zero factor");
 const rows=trueRows(factors),pivots=pivotsForward(rows,ambient);
 if(pivots.length!==r*P)throw Error("rank "+d+" got "+pivots.length+" expected "+r*P);
 cases.push({dimensions:dims,r,expected:r*P,row_rank:pivots.length,ambient,input_rows:rows.length,pivot_columns_zero_based:pivots,actual_factor_vectors_mod1009:factors});
}

console.log(JSON.stringify(cases,null,2));
