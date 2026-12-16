// Explicit core witnesses. Node.js, no packages. Mod 1009.
const P=1009,mod=x=>(x%P+P)%P;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const dot=(a,b)=>mod(a.reduce((v,x,i)=>v+x*b[i],0));
const tr=A=>vec(A[0].length,i=>A.map(r=>r[i]));
const kron=(a,b)=>a.flatMap(x=>b.map(y=>mod(x*y)));
function inv(x){let y=1;for(let j=P-2;j;j>>=1,x=x*x%P)if(j&1)y=y*x%P;return y;}
function ker(A){
  A=A.map(x=>new Float64Array(x));
  let m=A.length,n=A[0].length,J=[],K=[];
  if(n>1050)throw Error("matrix too wide");
  for(let j=0;j<n;j++){
    const i=J.length; let u=i; while(u<m&&!mod(A[u][j])) u++;
    if(u==m){K.push(j);continue;}
    [A[i],A[u]]=[A[u],A[i]];
    const r=A[i], t=inv(mod(r[j]));
    for(let l=0;l<j;l++)r[l]=mod(r[l]);
    for(let l=j;l<n;l++)r[l]=r[l]*t%P;
    for(let v=i+1;v<m;v++)if(mod(A[v][j])){
      const s=A[v],c=P-mod(s[j]);for(let l=j;l<n;l++)s[l]+=c*r[l];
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
 if(!d)return [0,0,0];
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
const catalog=[[12,6,3,17,1,3,1,4],[13,6,3,18,1,3,1,4],[13,6,3,17,1,3,1,4],[13,7,4,22,1,4,2,9],[14,6,3,19,1,3,1,4],[14,6,3,18,1,3,1,4],[14,7,4,23,1,4,1,5],[14,7,4,22,1,4,2,9],[15,6,3,19,1,3,1,4],[15,6,3,18,1,3,1,4],[15,7,4,25,1,4,1,5],[16,7,4,27,1,4,1,5],[16,7,4,26,1,4,1,5],[16,8,5,33,1,5,2,11],[17,7,3,24,1,4,1,5],[17,7,4,26,1,4,1,5],[17,8,4,30,1,5,1,6],[17,8,5,34,1,5,1,6],[18,7,3,25,1,4,1,5],[18,7,2,22,2,9,1,5],[18,7,4,27,1,4,1,5],[18,8,4,31,1,5,1,6],[18,8,5,35,1,5,1,6],[19,7,3,25,1,4,1,5],[19,7,3,25,1,5,1,6],[19,7,4,29,2,7,1,4],[19,8,4,32,1,5,1,6],[19,8,5,36,1,5,1,6],[20,7,3,26,1,4,1,5],[20,7,4,35,1,4,1,5],[20,7,4,30,2,7,1,4],[20,8,4,34,1,5,1,6],[20,8,4,32,1,5,1,6],[20,8,3,30,2,11,1,6],[20,8,5,37,2,9,1,5],[20,9,5,42,1,6,1,7],[21,7,3,27,1,4,1,5],[21,7,4,37,1,4,1,5],[21,7,4,32,2,7,1,4],[21,8,4,35,1,5,1,6],[21,8,3,32,2,11,1,6],[21,8,4,33,1,5,1,6],[21,8,5,38,2,9,1,5],[21,9,5,44,1,6,1,7],[21,9,5,42,1,6,1,7],[22,7,4,31,1,4,1,5],[22,7,4,36,1,4,1,5],[22,7,4,32,2,7,1,4],[22,7,2,26,1,5,1,6],[22,8,4,36,1,5,1,6],[22,8,4,36,1,6,1,7],[22,8,4,34,1,5,1,6],[22,8,5,39,2,9,1,5],[22,9,5,46,1,6,1,7],[22,9,5,43,1,6,1,7],[22,9,6,47,1,6,1,7],[22,9,6,47,2,11,1,6],[23,7,4,31,1,4,1,5],[23,7,3,32,1,4,1,5],[23,7,4,33,2,7,1,4],[23,7,2,27,1,5,1,6],[23,8,3,32,1,5,1,6],[23,8,4,34,1,5,1,6],[23,8,3,32,1,6,1,7],[23,8,4,35,2,9,1,5],[23,9,4,40,1,6,1,7],[23,9,5,43,1,6,1,7],[23,9,6,48,1,6,1,7],[23,9,3,35,2,13,1,7],[23,9,6,48,2,11,1,6],[23,10,6,57,1,7,1,8],[23,10,6,56,1,7,1,8],[24,7,3,32,1,4,1,5],[24,7,4,31,1,4,1,5],[24,7,4,41,1,4,1,5],[24,8,3,33,1,5,1,6],[24,8,4,35,1,5,1,6],[24,8,3,33,1,6,1,7],[24,8,4,36,2,9,1,5],[24,9,4,41,1,6,1,7],[24,9,5,45,1,6,1,7],[24,9,3,37,2,13,1,7],[24,9,6,49,1,6,1,7],[24,9,6,51,2,11,1,6],[24,9,6,49,2,11,1,6],[24,10,5,50,1,7,1,8]];
const found=new Set();let max=0,total=0;
for(const [a,k,n,H,l,r,u,v] of catalog){
 const types=[[n,H,1],[l,r,0],[u,v,0]];
 if(l*v-u*r!=1||k>=a||k<4||a<12||a>24||n<2||l<1||u<1)throw Error('edge');
 for(let A of types)for(let B of types)for(let same of A==B?[0,1]:[0]){
  const input=[a,k,...A,...B,same],key=input.join(" ");
  if(found.has(key))continue;found.add(key);
  for(let seed=1;seed<=2;seed++){
   let result=pair(...input,seed);
   if(result && !result[2]){console.log(key,seed,...result);max=Math.max(max,result[0]);total+=result[0];break;}
   if(seed==2)throw Error("FAIL "+key);
  }
 }
}
console.log("tests",found.size,"max",max,"total",total);
const fanlist=[
 [7,5,11,[[0,1],[1,3],[1,2],[1,1]]],
 [8,6,13,[[1,3],[1,2],[2,3],[1,1]]],
 [9,7,15,[[1,2],[3,5],[2,3],[1,1]]],
 [9,7,16,[[1,4],[1,3],[1,2]]],
 [10,8,17,[[2,3],[3,4],[1,1]]],
 [10,8,18,[[2,5],[1,2],[2,3]]],
 [10,9,16,[[0,1],[1,2]]]
];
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
   let lo=Math.max(1,Math.ceil(((r-E-D)*w+1)/(c-w)),
       B<=b+1-K?Math.ceil(((r-E-B)*w+1)/D)-w:0),hi=f;
   if(lo>hi)continue;
   const Z=B<=b-k?0:Math.max(0,E-2*(L-1)),A=1+(r-c)*w;
   while(lo<hi){
     const g=Math.floor((lo+hi)/2),slope=2*(w+g)+1-E+k*B-(g<Z?k*(k-1):0)-Math.max(0,Math.min(c,A-c*g));
     if(slope>=0)hi=g;else lo=g+1;
   }
   const g=lo,p=w+g;
   if(k*B*g-k*(k-1)*Math.min(g,Z)+Math.max(0,A-c*g)<=p*(E-p))return false;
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
function classify(a,b,E,lo,hi){
 const basic=check(a,b,E,lo,hi);
 if(basic)return basic;
 for(let k=4;k<a&&b>2*k-2;k++){
  if(!scalar(a,b,E,lo,k)&&!integer(a,b,E,hi,k))continue;
  if(core(a,b,E,k))return 'extra_core';
  for(let [A,K,n,H,l,r,u,v] of catalog)if(A==a&&K==k&&k*n<=b&&l*(E-k*H)>=r*(b-k*n)&&u*(E-k*H)<=v*(b-k*n))return 'marked';
 }
 return '';
}
const counts={higher:0,fan:0,integer:0,extra_core:0,marked:0};
let triples=0,uncovered=0;
for(let a=12;a<=24;a++)for(let b=65;b<=273;b++){
 const L=a+b-2;
 for(let E=3*b+1;E<=Math.floor(a*b*L/(3*L-5));E++){
  const r=a*b-E;
  const lo=Math.max(2*L-5,Math.floor((r-1)*L/(E+1))+1);
  const hi=Math.min((a-1)*(b-1)-1,Math.floor(r*L/E));
  if(lo>hi)continue;
  const c=classify(a,b,E,lo,hi);
  if(!c){if(++uncovered<=15)console.log('uncovered',a,b,E,lo,hi);continue;}
  counts[c]++;triples+=hi-lo+1;
 }
}
console.log("coverage",JSON.stringify(counts),"triples",triples);
if(uncovered)throw Error('uncovered '+uncovered);
