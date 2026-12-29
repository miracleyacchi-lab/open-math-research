
const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

function pivotsForward(A,n){
 const P=[];let i=0;
 for(let j=0;j<n&&i<A.length;j++){
  let k=i;while(k<A.length&&!A[k][j])k++;
  if(k===A.length)continue;
  [A[i],A[k]]=[A[k],A[i]];const S=A[i],iv=inv(S[j]);
  for(let l=j;l<n;l++)S[l]=(S[l]*iv)%p;
  for(let h=i+1;h<A.length;h++){const R=A[h],a=R[j];if(a===0)continue;R[j]=0;
   for(let l=j+1;l<n;l++)R[l]=(R[l]+p*p-a*S[l])%p;
  }
  P.push(j);i++;
 }
 return P;
}

const allB=[{"gap":0,"round":"floor","bs":[6,7,8,9,10,11,12]},{"gap":1,"round":"floor","bs":[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]},{"gap":2,"round":"floor","bs":[6,7,8]},{"gap":3,"round":"floor","bs":[6,7,8,9]},{"gap":0,"round":"ceil","bs":[6,7,8,9,11]}];
const cases=[];
for(const {gap,round,bs} of allB)for(const b of bs){
 const a=6,c=b+gap,P=a+b+c-2,ambient=a*b*c;
 const r=round==="floor"?Math.floor(ambient/P):Math.ceil(ambient/P),L=a+b-2;
 let seed=17;const next=()=>{seed=(seed*48271)%2147483647;return seed%p};
 const vec=n=>Array.from({length:n},next);
 const X=Array.from({length:r},()=>vec(a)),Y=Array.from({length:r},()=>vec(b));
 const Z=Array.from({length:r},(_,i)=>i<c?e(c,i):vec(c));
 if([...X,...Y,...Z].some(v=>v.every(x=>x===0)))throw Error("zero factor");
 const V=nulls(X.map((x,i)=>kron(x,Y[i])),a*b),E=a*b-r,q=E-L;
 if(V.length!==E)throw Error("bad scalar rank");
 const C=Array.from({length:r},(_,i)=>{
  const es=[...Array.from({length:a},(_,j)=>kron(e(a,j),Y[i])),...Array.from({length:b},(_,j)=>kron(X[i],e(b,j)))];
  const M=es.map(v=>V.map(F=>dot(v,F))),[A,P]=rr(M,E);
  if(P.length!==L)throw Error("bad true 2arm normal rank");
  return A.slice(0,L);
 });
 const N=C.slice(0,c).map(A=>nulls(A,E));
 if(N.some(B=>B.length!==q))throw Error("bad selected normal dim");
 const M=[];
 for(let j=c;j<r;j++)for(const row of C[j]){
   M.push(Int32Array.from(N.flatMap((B,i)=>B.map(F=>m(Z[j][i]*dot(row,F))))));
 }
 const pp=pivotsForward(M,c*q),corank=c*q-pp.length,expected=Math.min(ambient,r*P);
 if(ambient-corank!==expected)throw Error("bad actual tangent rank ("+[a,b,c,r,round]+") got "+(ambient-corank)+" expected "+expected);
 cases.push({a,b,c,r,round,E,q,scalarRank:r,localNormalRank:L,reducedRows:M.length,reducedCols:c*q,reducedRank:pp.length,originalRank:ambient-corank,ambient,corank,pivots:pp,originalX:X,originalY:Y,originalZ:Z});
}

if(typeof process!=="undefined"&&process.argv.includes("--literal"))console.log(JSON.stringify(cases));else for(const z of cases)console.log([z.b,z.c,z.r,z.round,z.ambient,z.originalRank,z.corank,z.reducedRank].join("\t"));