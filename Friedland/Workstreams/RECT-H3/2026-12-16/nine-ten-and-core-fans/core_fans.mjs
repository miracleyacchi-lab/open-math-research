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
function pair(p,k,n,H,m,G,same,seed){
 let z=seed;const rnd=()=> (z=z*48271%2147483647)%P;
 const group=(d,h)=>vec(p*d-h,()=>[vec(p,rnd),vec(d,rnd)]);
 const S=group(n,H), W=same?S:group(m,G);
 const A=S.map(([x,y])=>kron(x,y)),D=W.map(([x,y])=>kron(x,y));
 const F=ker(D);if(F.length!=G||ker(A).length!=H)return;
 for(let i=0;i<k;i++)if(ker(F.map(r=>r.slice(i*m,(i+1)*m))).length)return;
 const J=ker(tr(A.map(r=>r.slice(k*n))));
 const d=k*n-H;if(J.length!=d)return;
 const b=tr(J),eq=[];
 for(let l=0;l<S.length;l++){
   const [x,y]=S[l];
   for(let j=0;j<m;j++)eq.push(kron(b[l],F.map(r=>dot(x,vec(p,i=>r[i*m+j])))));
   if(same)for(let i=0;i<p;i++)eq.push(kron(b[l],F.map(r=>dot(y,r.slice(i*m,(i+1)*m)))));
 }
 for(let i=0;i<k;i++)for(let u=0;u<n;u++){
   const coeff=J.map(row=>dot(row,A.map(q=>q[i*n+u])));
   for(let j=0;j<m;j++)eq.push(kron(coeff,F.map(r=>r[i*m+j])));
 }
 const defect=ker(eq).length;
 return [d*G,eq.length,defect];
}
const cases=[
 [4,9,[1,2,0]],
 [5,12,[1,2,0]],
 [6,14,[1,3,2,0]],
 [7,17,[1,3,2,0]],
 [8,20,[1,3,2,0]],
 [8,19,[4,3,2,0]]
];
const done=new Set();
for(const [h,p,radii] of cases){
 let k=h+2;
 const type=v=>v?[v,(h-1)*v+(v==1?0:1)]:[1,h];
 for(let l=1;l<radii.length;l++){
  const edge=radii.slice(l-1,l+1);
  for(let a of edge)for(let b of edge)for(let same of (a==b?[0,1]:[0])){
   let v=[p,k,...type(a),...type(b),same],key=v.join(" ");
   if(done.has(key))continue;done.add(key);
   for(let seed=1;seed<=4;seed++){
      let result=pair(...v,seed);
      if(result && !result[2]){console.log(key,seed,...result);break;}
      if(seed==4)throw Error("FAIL "+key);
   }
  }
 }
}
