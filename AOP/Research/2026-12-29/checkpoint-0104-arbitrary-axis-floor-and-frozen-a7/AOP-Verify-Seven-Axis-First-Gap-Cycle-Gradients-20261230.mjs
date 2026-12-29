
const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

const n=7,ts=[[1,2,3,4,5,6,7],[1,2,4,8,16,32,64],[2,3,5,7,11,13,17],[1,3,6,10,15,21,28],[1,4,9,16,25,36,49]],ans=[];
const ks=[];
for(let rho=1;rho<=4;rho++){
 const T=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Math.abs(i-j)===1?1:Math.abs(i-j)===n-1?rho:0));
 const G=ts.map((t,id)=>{const M=T.map((r,i)=>r.map((x,j)=>m(x*(t[j]-t[i]))));const N=nulls(M,n);
  if(N.length!==1||N[0].some(x=>!x))throw Error("local rank");
  const p=N[0];if(id===0)ks.push(p);
  return T.flatMap((r,i)=>r.flatMap((_,j)=>i===j?[]:[m(p[i]*p[j]*(t[j]-t[i]))]));
 });
 const q=rr(G.slice(0,4),42)[1];
 if(q.length!==4)throw Error("gradient rank below four");
 ans.push({rho,cols:q,rows:G.slice(0,4).map(u=>q.map(k=>u[k]))});
}
for(let i=0;i<ks.length;i++)for(let j=0;j<i;j++)if(rank([ks[i],ks[j]],7)!==2)throw Error("coincident hyperplanes");
console.log(JSON.stringify({ans,kernels:ks,slopes:ts.slice(0,4)},null,2));
