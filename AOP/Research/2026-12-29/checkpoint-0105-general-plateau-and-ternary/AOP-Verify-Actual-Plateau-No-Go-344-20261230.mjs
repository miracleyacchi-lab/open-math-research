
const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

let seed=17;const next=()=>{seed=seed*48271%2147483647;return seed%p;};
const f=d=>Array.from({length:d},next),a=3,b=4,c=3,r=5;
const X=Array.from({length:r},()=>f(a)),Y=Array.from({length:r},()=>f(b)),
 Z=Array.from({length:r},(_,i)=>i<c?e(c,i):f(c)),w=f(r),Z4=Z.map((x,i)=>x.concat([w[i]]));
function trueT(Z){
 const g=Z[0].length,T=[];
 for(let i=0;i<r;i++){
  for(let k=0;k<a;k++)T.push(kron(kron(e(a,k),Y[i]),Z[i]));
  for(let k=0;k<b;k++)T.push(kron(kron(X[i],e(b,k)),Z[i]));
  for(let k=0;k<g;k++)T.push(kron(kron(X[i],Y[i]),e(g,k)));
 }
 return rr(T,a*b*g)[1];
}
const pa=rr(X.map((x,i)=>kron(x,Y[i])),a*b)[1], p3=trueT(Z),p4=trueT(Z4);
if(pa.length!==r||p3.length!==36||p4.length!==44)throw Error('literal rank fixture failed');
console.log(JSON.stringify({a,b,r,L:5,E:7,cStar:4,delta:4,X,Y,Z,w,pairPivots:pa,oldTruePivots:p3,newTruePivots:p4,firstOrderRank:p4.length-p3.length-r},null,2));