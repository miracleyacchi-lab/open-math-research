// Actual 4 x 6 x 7 tangent witness at rank 11, arithmetic modulo 1009.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

function matrixSeed(seed) {
 let z=seed;
 const next=()=>{z=(z*48271)%2147483647;return z%1009};
 const dims=[4,6,7],r=11;
 return Array.from({length:r},()=>dims.map(n=>Array.from({length:n},next)));
}
function tangent(points) {
 const dims=points[0].map(u=>u.length);
 return points.flatMap(point=>dims.flatMap((size,k)=>Array.from({length:size},(_,i)=>{
  const Q=point.map((u,j)=>j===k?e(size,i):u);
  return kron(kron(Q[0],Q[1]),Q[2]);
 })));
}
const pts=matrixSeed(17);
const t=tangent(pts), [rows,pivots]=rr(t,168);
if(pivots.length!==165)throw Error("true floor tangent rank mismatch");
if(pts.some(x=>x.some(u=>u.every(x=>x===0))))throw Error("zero factor");
const out={modulus:p,dimensions:[4,6,7],rank:11,actual_integer_factor_vectors:pts,scalar_count:t.length,row_rank:pivots.length,pivot_columns_zero_based:pivots};

console.log(JSON.stringify(out,null,2));

