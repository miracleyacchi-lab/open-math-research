// Explicit core witnesses. Node.js, no packages. Mod 1009.
const P=1009,mod=x=>(x%P+P)%P;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const dot=(a,b)=>mod(a.reduce((v,x,i)=>v+x*b[i],0));
const tr=A=>vec(A[0].length,i=>A.map(r=>r[i]));
const kron=(a,b)=>a.flatMap(x=>b.map(y=>mod(x*y)));
function inv(x){let y=1;for(let j=P-2;j;j>>=1,x=x*x%P)if(j&1)y=y*x%P;return y;}
function ker(A){
  A=A.map(x=>x.slice());
  let m=A.length,n=A[0].length,J=[],K=[];
  for(let j=0;j<n;j++){
    const i=J.length; let u=i; while(u<m&&!A[u][j]) u++;
    if(u==m){K.push(j);continue;}
    [A[i],A[u]]=[A[u],A[i]];
    const r=A[i], t=inv(r[j]);
    for(let l=j;l<n;l++)r[l]=r[l]*t%P;
    for(let v=i+1;v<m;v++)if(A[v][j]){
      const s=A[v],c=P-s[j];for(let l=j;l<n;l++)s[l]=(s[l]+c*r[l])%P;
    }
    J.push(j);
  }
  return K.map(j=>{
    let x=Array(n).fill(0);x[j]=1;
    for(let i=J.length-1;i>=0;i--)x[J[i]]=mod(-dot(A[i],x));
    return x;
  });
}
function pair(p,k,n,H,s,m,G,t,same,seed){
 let z=seed;const rnd=()=> (z=z*48271%2147483647)%P;
 const unit=(d,i)=>vec(d,u=>+(i==u));
 const group=(d,h,r)=>vec(p*d-h-r,()=>[vec(p,rnd),vec(d,rnd)]);
 // Mark in source has row index 0; if a different group is marked its row index is 1.
 const a=0,c=same?0:1;
 const S=group(n,H,s), W=same?S:group(m,G,t);
 const A=S.map(([x,y])=>kron(x,y)),D=W.map(([x,y])=>kron(x,y));
 const R=A.slice();if(s)R.push(kron(unit(p,a),unit(n,0)));if(t)D.push(kron(unit(p,c),unit(m,0)));
 const F=ker(D);if(F.length!=G||ker(R).length!=H)return;
 const J=ker(tr(A.map(r=>r.map((x,i)=>(i>=k*n&&i%n>=s)?x:null).filter(x=>x!=null))));
 const d=k*n-H+s*(p-k-1);if(J.length!=d)return;
 const b=tr(J),eq=[];
 for(let l=0;l<S.length;l++){
   const [x,y]=S[l];
   for(let j=0;j<m;j++)eq.push(kron(b[l],F.map(r=>dot(x,vec(p,i=>r[i*m+j])))));
   if(same)for(let i=0;i<p;i++)eq.push(kron(b[l],F.map(r=>dot(y,r.slice(i*m,(i+1)*m)))));
 }
 function domain(i,u,v){
   const coeff=J.map(row=>dot(row,A.map(q=>q[i*n+u])));
   for(let j=0;j<m;j++)eq.push(kron(coeff,F.map(r=>r[v*m+j])));
   if(t&&v==c)for(let l=0;l<p;l++)if(l!=c)eq.push(kron(coeff,F.map(r=>r[l*m])));
 }
 for(let i=0;i<k;i++)for(let u=s;u<n;u++)domain(i,u,i);
 if(s)for(let i=k;i<p;i++)domain(i,0,a);
 const defect=ker(eq).length;
 return [d*G,eq.length,defect];
}
const types=[[1,3,0],[2,7,0],[4,15,1]];
for(let A of types)for(let B of types)for(let same of A==B?[0,1]:[0]){
 const v=[10,6,...A,...B,same],key=v.join(" ");
 for(let seed=1;seed<=4;seed++){
   let result=pair(...v,seed);
   if(result && !result[2]){console.log(key,seed,...result);break;}
   if(seed==4)throw Error("FAIL "+key);
 }
}
