// Exact polynomial module/row test regression, not a full unspecialized actual tangent computation.

const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

const pow=(x,n)=>{let z=1;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z};
const transpose=A=>A[0].map((_,j)=>A.map(row=>row[j]));
const config=[
 {b:64,c:81,r:141,k:57,D:6,d:8,n:70,l:10,pairCount:1,q:7,v:0,s:0,paired:[[0,1]],designated:[0]},
 {b:121,c:137,r:255,k:114,D:6,d:8,n:127,l:9,pairCount:2,q:14,v:1,s:1,paired:[[8,7],[0,1]],designated:[8,0]}
];
function test(cfg) {
 const {k,d,n,l,pairCount,q,v,s,paired,designated}=cfg;
 const δ=k*l-d*n;if(δ%l!==s||q*l+v!==n)throw Error("arithmetic");
 let curr=1;
 const A=Array.from({length:q-1},()=>Array.from({length:l},()=>curr++));
 for(const [i,j] of paired) A[0][j]=A[0][i];
 const B=Array.from({length:l},(_,i)=>i<l-v?0:curr++);
 const excluded=new Set([...A.flat(),...B]);
 let last,rootsLast;
 if(v===0){
  last=Array.from({length:l},()=>curr++);
  rootsLast=last.map(x=>m(-inv(x)));
 }else{
  if(v!==1||(p-1)%l!==0)throw Error("unsupported regression layout");
  const prim=Array.from({length:p-1},(_,j)=>j+1).find(x=>pow(x,l)===1&&Array.from({length:l-1},(_,j)=>j+1).every(y=>pow(x,y)!==1));
  const mult=Array.from({length:p-1},(_,j)=>j+1).find(x=>Array.from({length:l},(_,j)=>m(x*pow(prim,j))).every(y=>!excluded.has(y)));
  if(!prim||!mult)throw Error("no cyclic roots");
  last=[mult];rootsLast=Array.from({length:l},(_,j)=>m(-inv(m(mult*pow(prim,j)))));
 }
 const roots=[...new Set([...excluded].filter(x=>x!==0).map(x=>m(-inv(x))).concat(rootsLast))];
 const vectors=[], pairedVectors=[];
 for(const t of roots){
  const pre=Array.from({length:l},(_,j)=>A.reduce((v,u)=>m(v*(1+t*u[j])),1));
  const M=Array.from({length:l},(_,i)=>Array.from({length:l},(_,j)=>m(pre[i]*((i===j?1:0)+t*(i===(j+v)%l?(v===0?last[j]:last[0]):0))*(1+t*B[j]))));
  let Q=nulls(transpose(M),l);
  const special=paired.findIndex(([i,j])=>m(1+t*A[0][i])===0&&m(1+t*A[0][j])===0);
  if(Q.length!==(special<0?1:2))throw Error("wrong spectral nullity");
  if(special>=0){if(!Q.some(z=>z[designated[special]]===1&&z.reduce((a,x)=>a+(x!==0),0)===1))throw Error("bad special direction");pairedVectors[special]=e(l,designated[special]);}
  for(const z of Q)vectors.push({t,z});
 }
 if(vectors.length!==n||pairedVectors.length!==pairCount)throw Error("wrong split-root count");
 const rows=[];
 for(let i=0;i<d;i++){
  const first=Math.floor(i*n/l),final=Math.floor(((i+1)*n-1)/l),width=final-first+1;
  for(const {t,z} of vectors){
   const row=new Map();let T=1;
   for(let j=0;j<width;j++){z.forEach((u,a)=>{if(u)row.set((first+j)*l+a,m(T*u));});T=m(T*t);}
   rows.push(row);
  }
 }
 const tailColumn=Math.floor(d*n/l), lastUnvisited=s?tailColumn+1:tailColumn;
 const p0=Math.min(pairCount,s);
 for(let j=0;j<pairCount;j++){
   const col=j<p0?tailColumn:lastUnvisited;
   rows.push(new Map([[col*l+designated[j],1]]));
 }
 const P=new Map();
 for(const row of rows){
   for(;;){
    if(row.size===0)break;
    const i=Math.min(...row.keys()),c=row.get(i);
    if(!P.has(i)){const x=inv(c);for(const [j,u] of row)row.set(j,m(u*x));P.set(i,row);break;}
    for(const [j,u] of P.get(i)){const v0=m((row.get(j)??0)-c*u);if(v0)row.set(j,v0);else row.delete(j);}
   }
 }
 if(P.size!==n*d+pairCount)throw Error("truncated test row rank mismatch");
 return {...cfg,delta:δ,variables:k*l,row_rank:P.size,tail_tests:{p0,tailColumn,lastUnvisited},determinant_degree:vectors.length,number_of_distinct_roots:roots.length,all_spectral_coefficient_matrices_encoded:{A,B,last},pivot_columns_zero_based:Array.from(P.keys()),collision_covectors:pairedVectors};
}
const result=config.map(test);

console.log(JSON.stringify(result,null,2));
