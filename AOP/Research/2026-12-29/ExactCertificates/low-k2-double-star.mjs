// AOP low-k2 actual double-star regression.
// Finite regression only, not an assumption of the symbolic proof.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));
const d=7,b=4,q=6,t=0,pairs=[[1,2],[3,4]],helpers=[5,6],fp=e(d,0);
const X0=Array.from({length:d},(_,i)=>e(d,i)),Y0=Array.from({length:d},(_,i)=>[1,i+1,(i+1)**2]);
const chi0=e(d,0).map((_,j)=>+[0,2,4].includes(j)),chi1=e(d,0).map((_,j)=>j===0?0:1);
const W0=[e(d,5),e(d,1).map((v,i)=>v-e(d,5)[i]),e(d,6),e(d,3).map((v,i)=>v-e(d,6)[i]),e(d,2).map((v,i)=>v-e(d,0)[i]),e(d,4).map((v,i)=>v-e(d,0)[i])];
const V0=[e(3,0),e(3,2),e(3,0),e(3,2),e(3,0),e(3,0)].map((v,i)=>i===1||i===3?v:[0,0,0]);
const xall=[],yall=[],results=[];
for(let tau=1;tau<=3;tau++){
 const chi=chi0.map((x,i)=>m(x+tau*chi1[i]));
 const WW=W0.map(row=>row.map((v,j)=>m(v-dot(chi,row)*fp[j])));
 const X=X0.concat(WW),Y=Y0.map(r=>r.concat([0])).concat(V0.map(v=>v.map(m).concat([1])));
 const V=nulls(X.map((x,i)=>kron(x,Y[i])),d*b);
 const Ns=Array.from({length:5},(_,idx)=>{
  const eqs=[...Array.from({length:d},(_,i)=>kron(e(d,i),Y[idx])),...Array.from({length:b},(_,j)=>kron(X[idx],e(b,j)))];
  return nulls(eqs.map(z=>V.map(F=>dot(z,F))),V.length);
 });
 const Ci=pairs.map(([i,j])=>nulls(Ns[i].concat(Ns[j]),V.length));
 const M=Ns[0].map(F=>Ci.flatMap(Q=>Q.map(x=>dot(x,F))));
 if(V.length!==15||Ns.some(N=>N.length!==6)||Ci.some(C=>C.length!==3)||rank(M,6)!==6)throw Error("regression failure");
 results.push({tau,scalar_rank:d*b-V.length,normal_dimensions:Ns.map(N=>N.length),quotients:Ci.map(C=>C.length),transfer_rank:rank(M,6),actual_prefix_star_matrix_mod1009:M});
}

console.log(JSON.stringify(results,null,2));
