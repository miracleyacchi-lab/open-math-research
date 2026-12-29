// Fixed actual modulus witnesses for the odd-product diagonal proof.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

let z=17;const next=()=>{z=(z*48271)%2147483647;return z%p};
const vec=n=>Array.from({length:n},next);
const dims=[3,3,4],pts=Array.from({length:4},()=>dims.map(vec));
const tangent=pts.flatMap(point=>dims.flatMap((sz,k)=>Array.from({length:sz},(_,i)=>{
 const q=point.map((u,j)=>j===k?e(sz,i):u);return kron(kron(q[0],q[1]),q[2]);
})));
const X=Array.from({length:4},()=>[vec(3),vec(3)]),Y=Array.from({length:3},()=>[vec(3),vec(2)]);
const cross=[...X.flatMap(([a,b])=>Array.from({length:2},(_,j)=>kron(kron(a,b),e(2,j)))),
...Y.flatMap(([a,c])=>Array.from({length:3},(_,j)=>kron(kron(a,e(3,j)),c)))];
const rt=rr(tangent,36)[1],rc=rr(cross,18)[1];
if(rt.length!==32||rc.length!==17)throw Error("literal base rank mismatch");
const R={modulus:p,tangent:{dims,points:pts,rank:rt.length,pivots:rt},cross:{dims:[3,3,2],left:X,right:Y,rank:rc.length,pivots:rc}};

console.log(JSON.stringify(R,null,2));
