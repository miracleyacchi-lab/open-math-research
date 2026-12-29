// Actual (d,B,r)=(13,4,27) with two inserted scalar marks. Rejected exceptional trials are retained in output.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

const d=13,b=4,q=10,t=0,pairs=[[1,2],[3,4]],helpers=[9,10],fp=e(d,0),Yconst=[[3,5,7],[1,1,0],[1,2,0],[1,0,1],[1,0,2],[1,3,0],[1,4,0],[1,0,3],[1,0,4],[1,7,11],[1,13,19],[1,17,23],[1,29,31]];
const X0=Array.from({length:d},(_,i)=>e(d,i));
const Xstar=[[11,5,7],[12,6,8]].map(L=>Array.from({length:d},(_,i)=>+L.includes(i)));
const Ystar=[[13,17,19],[23,29,31]];
const chi0=Array.from({length:d},(_,i)=>+[0,2,4,5,6,7,8,11,12].includes(i));
const chi1=Array.from({length:d},(_,i)=>i===0?0:1);
const sub=(v,w)=>v.map((x,i)=>m(x-w[i]));
const W0=[e(d,9),sub(e(d,1),e(d,9)),e(d,10),sub(e(d,3),e(d,10)),...[2,4,5,6,7,8,11,12].map(j=>sub(e(d,j),fp))];
const V0=Array.from({length:d-1},(_,i)=>i===1||i===3?[1,0,0]:[0,0,0]);
const results=[];
for(const [delta,tau] of [[1,1],[2,3],[3,4]]){
 const Y0=Yconst.map(v=>v.slice());
 Y0[2][2]+=delta;Y0[4][1]+=delta;
 Y0[5][2]+=5*delta*delta;Y0[6][2]+=7*delta*delta;
 Y0[7][1]+=11*delta*delta;Y0[8][1]+=13*delta*delta;
 const chi=chi0.map((v,i)=>m(v+tau*chi1[i]));
 const W=W0.map(w=>w.map((v,i)=>m(v-dot(w,chi)*fp[i])));
 const X=X0.concat(Xstar,W),Y=Y0.concat(Ystar).map(u=>[...u,0]).concat(V0.map(v=>[...v.map(c=>m(-c)),1]));
 const V=nulls(X.map((x,i)=>kron(x,Y[i])),d*b);
 const Ns=[0,1,2,3,4].map(idx=>{
  const eqs=[...Array.from({length:d},(_,i)=>kron(e(d,i),Y[idx])),...Array.from({length:b},(_,j)=>kron(X[idx],e(b,j)))];
  return nulls(eqs.map(z=>V.map(F=>dot(z,F))),V.length);
 });
 const C=pairs.map(([i,j])=>nulls(Ns[i].concat(Ns[j]),V.length));
 const M=Ns[0].map(F=>C.flatMap(Q=>Q.map(row=>dot(row,F))));
 const passes=V.length===25&&Ns.every(N=>N.length===10)&&C.every(Q=>Q.length===5)&&rank(M,10)===10;
 results.push({delta,tau,passes,scalar_rank:d*b-V.length,normal_dimensions:Ns.map(N=>N.length),quotient_dimensions:C.map(Q=>Q.length),true_transfer_rank:rank(M,10),transfer_matrix_mod1009:M,actual_X:X,actual_Y:Y});
}

if(!results[0].passes) throw Error("designated fixed witness delta=1,tau=1 failed");

console.log(JSON.stringify(results,null,2));
