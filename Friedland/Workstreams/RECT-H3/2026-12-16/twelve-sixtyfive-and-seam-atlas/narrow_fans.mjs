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
const fanlist=[
 [7,5,11,[[0,1],[1,3],[1,2],[1,1]]],
 [8,6,13,[[1,3],[1,2],[2,3],[1,1]]],
 [9,7,15,[[1,2],[3,5],[2,3],[1,1]]],
 [9,7,16,[[1,4],[1,3],[1,2]]],
 [10,8,17,[[2,3],[3,4],[1,1]]],
 [10,8,18,[[2,5],[1,2],[2,3]]],
 [10,9,16,[[0,1],[1,2]]]
];
const found=new Set();
for(const [k,h,p,fractions] of fanlist){
 for(let j=1;j<fractions.length;j++){
  const [[i,n],[l,m]]=fractions.slice(j-1,j+1);
  if(n*l-i*m!=1)throw Error("non-unimodular edge");
  const edge=[[n,(h-1)*n+i],[m,(h-1)*m+l]];
  for(const A of edge)for(const B of edge)for(const self of (A==B?[0,1]:[0])){
    let v=[p,k,...A,...B,self],key=v.join(' ');
    if(found.has(key))continue;found.add(key);
    for(let seed=1;seed<=4;seed++){
      let result=pair(...v,seed);
      if(result && !result[2]){console.log(key,seed,...result);break}
      if(seed==4)throw Error("FAIL "+key+" "+result);
    }
  }
 }
}
// Exact finite comparisons. r and E fixed on each c interval.
const extra=[
 [6,4,9,0,1,1,1],[7,5,12,0,1,1,1],[8,6,14,0,1,1,1],[9,7,17,0,1,1,1],
 [10,8,19,1,4,1,1],[10,8,20,0,1,1,1],
 ...fanlist.map(([k,h,p,f])=>[k,h,p,...f[0],...f[f.length-1]])
];
function core(a,b,E,k){
 const B=b-k;
 for(let t=0;t<=a+k-2;t++){
  const H=E-t,h=Math.ceil(H/B),T=Math.floor(B/h);
  if(h<2||T<k)continue;
  const p=a-Math.ceil(((a-1)*k-t)/T);
  if(p<k||p>=a||(p-1)*k<t||p+k-1<t)continue;
  if(h+(h-1)*Math.max(0,k-h)<=p)return "higher";
  const z=H-(h-1)*B;
  for(const [K,M,P,n,d,u,v] of extra)
   if(K===k&&M===h&&p>=P&&d*z>=n*B&&v*z<=u*B)return "fan";
 }
 return "";
}
function scalar(a,b,E,c,k){
 const L=a+b-2,f=E-L,D=c-L;
 return f>=L&&E<=(k+1)*(b-1)&&((k-1)*L-E)*D>=L*L
   &&k*(b-2*k+2)*L*f>=(b-k+1)*E*E
   &&f*D*L-L*L*L>=(a+k-3)*(f*f-L*L);
}
function integer(a,b,E,c,k){
 const r=a*b-E,L=a+b-2,D=c-L,f=E-L,K=Math.ceil(E/(b-1));
 for(let w=1;w<L;w++){
   const B=L-w;
   const g0=Math.max(1,Math.ceil(((r-E-D)*w+1)/(c-w)),
       B<=b+1-K?Math.ceil(((r-E-B)*w+1)/D)-w:0);
   for(let g=g0;g<=f;g++){
    const p=w+g,z=B<=b-k?0:Math.min(g,Math.max(0,E-2*(L-1)));
    if(k*B*g-k*(k-1)*z+Math.max(0,1+r*w-c*p)<=p*(E-p))return false;
   }
 }
 return true;
}
function check(a,b,E,lo,hi){
 let ks=4;
 while(ks<=10&&!scalar(a,b,E,lo,ks))ks++;
 if(ks<=10){
  const c=core(a,b,E,ks);
  if(c)return c;
 }
 if(ks>4&&core(a,b,E,ks-1)&&integer(a,b,E,hi,ks-1))return "integer";
 return "";
}
const counts={higher:0,fan:0,integer:0};
let triples=0;
for(let a=12;a<=24;a++)for(let b=274;b<600;b++){
 const L=a+b-2;
 for(let E=3*b+1;E<=Math.floor(a*b*L/(3*L-5));E++){
  const r=a*b-E;
  const lo=Math.max(2*L-5,Math.floor((r-1)*L/(E+1))+1);
  const hi=Math.min((a-1)*(b-1)-1,Math.floor(r*L/E));
  if(lo>hi)continue;
  const c=check(a,b,E,lo,hi);
  if(!c)throw Error('uncovered '+[a,b,E,lo,hi]);
  counts[c]++;triples+=hi-lo+1;
 }
}
console.log("coverage",JSON.stringify(counts),"triples",triples);
