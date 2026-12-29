
const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

let z=17;const vec=n=>Array.from({length:n},()=>{z=(z*48271)%2147483647;return z%p});
const dims=[5,5,9], pts=Array.from({length:13},()=>dims.map(vec));
const rows=pts.flatMap(point=>dims.flatMap((sz,k)=>Array.from({length:sz},(_,i)=>{
 const q=point.map((u,j)=>j===k?e(sz,i):u);return kron(kron(q[0],q[1]),q[2]);
})));
const pivots=rr(rows,225)[1],out={modulus:p,dims,points:pts,rank:pivots.length,pivots};
if(pivots.length!==221)throw Error("rank");

console.log(JSON.stringify(out,null,2));
