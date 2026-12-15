const text = x => console.log(JSON.stringify(x));
// Literal actual pair+third labels in {0,...,7}; exact GF(1009) normal/Gale rank.
const prime=1009;
const assert=t=>{if(!t)throw Error("assertion failed")};
function power(a,k){let out=1;while(k){if(k&1)out=out*a%prime;a=a*a%prime;k>>=1}return out}
function rref(rows,n){
 let M=rows.map(r=>Array.from(r,x=>(x%prime+prime)%prime)), piv=[];
 for(let j=0;j<n;j++){
  let k=piv.length,i=k;while(i<M.length&&!M[i][j])i++;
  if(i===M.length)continue;
  [M[k],M[i]]=[M[i],M[k]];let u=power(M[k][j],prime-2);
  for(let l=j;l<n;l++)M[k][l]=M[k][l]*u%prime;
  for(let h=0;h<M.length;h++)if(h!==k&&M[h][j]){
   const z=M[h][j];for(let l=j;l<n;l++)M[h][l]=(M[h][l]+prime*prime-z*M[k][l])%prime;
  }
  piv.push(j);if(piv.length===M.length)break;
 }
 return [M,piv]
}
function nullspace(rows,n){
 const [M,piv]=rref(rows,n), P=new Set(piv), vectors=[];
 for(let j=0;j<n;j++)if(!P.has(j)){
  const u=Array(n).fill(0);u[j]=1;
  for(let i=0;i<piv.length;i++)u[piv[i]]=(prime-M[i][j])%prime;
  vectors.push(u);
 }
 return vectors;
}
function witness(a,b,c,seed){
 let st=seed>>>0;
 function coord(){st^=st<<13;st^=st>>>17;st^=st<<5;return (st>>>0)%8}
 const N=a*b,L=a+b-2,r=Math.ceil(N*c/(L+c));
 const x=Array.from({length:r},()=>Array.from({length:a},coord));
 const y=Array.from({length:r},()=>Array.from({length:b},coord));
 const z=Array.from({length:r},()=>Array.from({length:c},coord));
 const unit=(n,k)=>Array.from({length:n},(_,j)=>+(j===k));
 const prod=(x,y)=>x.flatMap(u=>y.map(v=>u*v));
 const rad=x.map((u,i)=>prod(u,y[i]));
 const G=nullspace(Array.from({length:c},(_,i)=>z.map(v=>v[i])),r);
 assert(rref(rad,N)[1].length===r&&r===N-L-2&&G.length===r-c);
 const cols=[];
 for(let i=0;i<r;i++){
  const tangent=[...Array.from({length:a},(_,j)=>prod(unit(a,j),y[i])),
                 ...Array.from({length:b},(_,j)=>prod(x[i],unit(b,j)))];
  const K=nullspace([...rad,...tangent],N);assert(K.length===2);
  for(let u of K)cols.push(G.flatMap(row=>u.map(w=>w*row[i]%prime)));
 }
 const rank=rref(cols,G.length*N)[1].length;
 assert(rank===2*r);
 return {a,b,c,r,seed,prime,gale_rank:rank,full_tangent_rank:a*b*c};
}
for(let [a,b,c] of [[5,6,14],[5,6,15],[6,7,23],[6,7,24]])
 text(witness(a,b,c,7349+100*a+c));
