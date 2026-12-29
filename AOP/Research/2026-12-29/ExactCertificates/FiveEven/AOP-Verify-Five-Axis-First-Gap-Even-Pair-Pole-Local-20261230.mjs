
const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

const sets=[[1,2,3,4,5],[1,2,4,8,16],[2,3,5,7,11]], results=[], kernels=[];
for(const rho of [1,2,3]){
 const entries=Array.from({length:5},(_,j)=>Array.from({length:5},(_,i)=>j!==i&&((i+1)%5===j||(j+1)%5===i)?(i+j===4 && Math.abs(i-j)===4 ?rho:1):0));
 const grad=[], pp=[];
 for(const t of sets){
  const M=entries.map((r,j)=>r.map((x,i)=>m(x*(t[i]-t[j]))));
  const P=nulls(M,5);
  if(P.length!==1||P[0].some(x=>!x))throw Error("bad kernel");
  const p=P[0];pp.push(p);
  grad.push(M.flatMap((r,j)=>r.flatMap((x,i)=>j===i?[]:[m((t[i]-t[j])*p[i]*p[j])])));
 }
 kernels.push(pp[0]);
 const cols=rr(grad,20)[1];
 if(cols.length!==3)throw Error("gradient rank not three");
 results.push({rho,slopes:sets,kernels:pp,gradientPivotCols:cols,gradientRowsOnPivotCols:grad.map(r=>cols.map(j=>r[j]))});
}
if(kernels.some((x,i)=>kernels.slice(0,i).some(y=>rank([x,y],5)!==2)))throw Error("coincident limiting planes");
console.log(JSON.stringify({p,results,kernels},null,2));
