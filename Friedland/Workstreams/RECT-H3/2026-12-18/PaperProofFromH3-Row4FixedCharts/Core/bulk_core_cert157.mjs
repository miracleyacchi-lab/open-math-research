import fs from "node:fs";
import {createHash} from "node:crypto";
const prime=1009, mod=x=>(x%prime+prime)%prime;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const tr=A=>vec(A[0].length,i=>A.map(r=>r[i]));
const kron=(x,y)=>x.flatMap(a=>y.map(b=>mod(a*b)));
const dot=(x,y)=>mod(x.reduce((s,a,i)=>s+a*y[i],0));
const mv=(A,x)=>A.map(r=>dot(r,x));
function inv(x){let y=1;for(let j=prime-2;j;j>>=1,x=x*x%prime)if(j&1)y=y*x%prime;return y;}
function eliminate(M){
 const A=M.map(r=>r.slice()),rs=M.map((_,i)=>i);
 const m=A.length,n=A[0].length,piv=[],free=[],pval=[];
 let det=1;
 for(let j=0;j<n;j++){
  const i=piv.length; let a=i;
  while(a<m&&!A[a][j])a++;
  if(a===m){free.push(j);continue;}
  if(a!==i){[A[i],A[a]]=[A[a],A[i]];[rs[i],rs[a]]=[rs[a],rs[i]];det=mod(-det);}
  const pv=A[i][j];det=mod(det*pv);pval.push(pv);
  const z=inv(pv);
  for(let c=j;c<n;c++)A[i][c]=mod(A[i][c]*z);
  for(let b=i+1;b<m;b++)if(A[b][j]){
   const z=A[b][j];
   for(let c=j;c<n;c++)A[b][c]=mod(A[b][c]-z*A[i][c]);
  }
  piv.push(j);
 }
 const basis=free.map(j=>{
  const x=vec(n,i=>+(i===j));
  for(let i=piv.length-1;i>=0;i--)x[piv[i]]=mod(-dot(A[i],x));
  if(mv(M,x).some(Boolean))throw Error("bad nullvector");
  return x;
 });
 return {r:piv.length,piv,free,rows:rs.slice(0,piv.length),pval,basis,det};
}
function minorCert(M,out){
 const S=out.rows.map(i=>out.piv.map(j=>M[i][j]));
 const t=eliminate(S);
 if(t.r!==S.length||t.det===0)throw Error("bad pivot minor");
 return {rows:out.rows,cols:out.piv,det:t.det};
}
function receipt(v,seed){
 const [p,k,n,H,m,G,same]=v; let z=seed;
 const rnd=()=> (z=z*48271%2147483647)%prime;
 const group=(n,H)=>vec(p*n-H,()=>[vec(p,rnd),vec(n,rnd)]);
 const S=group(n,H), W=same?S:group(m,G);
 const A=S.map(([x,y])=>kron(x,y)),D=W.map(([x,y])=>kron(x,y));
 const a=eliminate(A),f=eliminate(D);
 if(a.basis.length!==H||f.basis.length!==G)throw Error("wrong radial ranks");
 const F=f.basis;
 const marks=vec(k,i=>F.map(q=>q.slice(i*m,(i+1)*m))).map(X=>minorCert(X,eliminate(X)));
 if(marks.some(c=>c.cols.length!==m))throw Error("bad marked rank");
 const U=tr(A.map(r=>r.slice(k*n))), j=eliminate(U);
 if(j.basis.length!==k*n-H)throw Error("wrong J nullity");
 const J=j.basis, B=tr(J), eq=[];
 for(let l=0;l<S.length;l++){
  const [x,y]=S[l];
  for(let b=0;b<m;b++) eq.push(kron(B[l],F.map(r=>dot(x,vec(p,i=>r[i*m+b])))));
  if(same)for(let i=0;i<p;i++)eq.push(kron(B[l],F.map(r=>dot(y,r.slice(i*m,(i+1)*m)))));
 }
 for(let i=0;i<k;i++) for(let u=0;u<n;u++){
  const coeff=J.map(row=>dot(row,A.map(q=>q[i*n+u])));
  for(let b=0;b<m;b++)eq.push(kron(coeff,F.map(r=>r[i*m+b])));
 }
 const e=eliminate(eq);
 if(e.basis.length)throw Error("defective ordered matrix");
 return {v,seed,S,W,F,J,target:minorCert(D,f),source:minorCert(A,a),
  unselected:minorCert(U,j),marks,ordered:minorCert(eq,e),
  dims:[eq.length,eq[0].length],
  crc:createHash('sha256').update(JSON.stringify(eq)).digest('hex')};
}
const inp=fs.readFileSync(process.argv[2],"utf-8").trim().split(/\n/);
const out=inp.map(line=>{
 const a=line.trim().split(/\s+/).map(Number);
 const r=receipt(a.slice(0,7),a[7]);
 if(r.dims[0]!==a[9]||r.dims[1]!==a[8]||a[10]!==0)throw Error("catalog mismatch");
 return r;
});
const keys=new Set(out.map(x=>x.v.join(":")));
if(keys.size!==76||out.length!==76)throw Error("catalog count");
fs.writeFileSync(process.argv[3],out.map(v=>JSON.stringify(v)).join("\n")+"\n");
console.log(JSON.stringify({count:out.length,diagonal:out.filter(x=>x.v[6]).length,
  largestRows:Math.max(...out.map(r=>r.dims[0])),largestCols:Math.max(...out.map(r=>r.dims[1])),
  verifiedField:prime,exactKernelLift:"separate Lean theorem"}));
