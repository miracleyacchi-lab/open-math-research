// Actual d=9, B0=3 shared-receiver pole residue; one-based row labels in the paper.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

const Y=[[1,0,0],[1,1,1],[1,2,5],[1,3,7],[1,4,18],[1,5,30],[1,6,37],[1,7,58],[1,8,64]];
const cross=([a,b,c],[u,v,w])=>[m(b*w-c*v),m(c*u-a*w),m(a*v-b*u)];
const pairs=[[1,2],[3,4],[5,6],[7,8]], indices=Array.from({length:8},(_,i)=>i+1);
const opts=Array.from({length:3},(_,i)=>e(3,i));
function block(beta,v) {
 const [i,j]=pairs[beta];
 return [e(8,i-1),e(8,j-1),indices.map(l=>{
  if(l===i||l===j) return 0;
  const ell=cross(Y[l],Y[i]), ell0=cross(Y[l],Y[0]);
  return m(dot(ell0,Y[j])*inv(dot(ell,Y[j]))*dot(ell,v));
 })];
}
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++)if(!dot(cross(Y[i],Y[j]),Y[k]))throw Error("dependent actual triple "+i+" "+j+" "+k);
let success;
loop: for(let h=0;h<3;h++)for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let c=0;c<3;c++) {
 const B=[h,x,y,c].map((w,b)=>block(b,opts[w]));
 const X=B[0].concat(B[1]), Y=B[0].concat(B[2]), C=B[3];
 const KX=nulls(X,8),KY=nulls(Y,8), IX=KX.map(v=>C.map(row=>dot(row,v))),IY=KY.map(v=>C.map(row=>dot(row,v)));
 if(KX.length===2&&KY.length===2&&rank(IX,3)===2&&rank(IY,3)===2&&rank(IX.concat(IY),3)===3) {
   success={v_coordinate_zero_based:[h,x,y,c],blocks:B,KX,KY,IX,IY}; break loop;
 }
}
if(!success)throw Error("no witness");
console.log(JSON.stringify(success,null,2));
