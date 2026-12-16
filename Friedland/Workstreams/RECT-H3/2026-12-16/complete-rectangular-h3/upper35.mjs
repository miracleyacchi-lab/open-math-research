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
const catalog=[[13,5,4,15,1,2,1,3],[13,5,3,14,1,2,1,3],[13,5,3,18,1,2,1,3],[13,6,3,14,1,3,1,4],[13,6,3,17,1,3,1,4],[13,6,3,18,1,3,1,4],[14,5,5,17,1,2,1,3],[14,5,3,15,1,2,1,3],[14,6,3,15,1,3,1,4],[14,6,3,18,1,3,1,4],[14,6,3,19,1,3,1,4],[15,5,6,19,1,2,1,3],[15,5,5,18,1,2,1,3],[15,5,4,17,1,2,1,3],[15,5,3,17,1,2,1,3],[15,6,4,20,1,2,1,3],[15,6,4,21,1,2,1,3],[15,6,3,18,1,3,1,4],[15,6,3,19,1,3,1,4],[15,6,3,23,2,7,1,4],[15,7,4,23,1,4,1,5],[15,7,4,25,1,4,1,5],[16,5,3,17,1,1,1,2],[16,5,6,20,1,2,1,3],[16,5,5,19,1,2,1,3],[16,5,4,18,1,2,1,3],[16,6,3,18,1,3,1,4],[16,6,3,18,1,4,1,5],[16,5,7,21,1,4,1,5],[16,7,4,24,1,4,1,5],[16,7,4,26,1,4,1,5],[16,7,4,27,1,4,1,5],[17,5,3,20,1,2,1,3],[17,6,4,20,1,3,1,4],[17,6,4,20,1,4,1,5],[17,6,3,20,1,3,1,4],[17,7,4,24,1,4,1,5],[17,7,4,25,1,4,1,5],[17,7,4,26,1,4,1,5],[17,6,5,25,1,5,1,6],[17,7,3,24,1,4,1,5],[18,6,4,22,1,2,1,3],[18,6,4,22,1,3,1,4],[18,6,4,22,1,4,1,5],[18,6,3,21,1,3,1,4],[18,6,3,25,1,3,1,4],[18,7,4,25,1,4,1,5],[18,7,4,27,2,7,1,4],[18,7,4,27,1,4,1,5],[18,7,3,25,1,4,1,5],[19,6,4,22,1,2,1,3],[19,6,4,22,1,3,1,4],[19,6,4,22,1,4,1,5],[19,6,4,24,1,4,1,5],[19,7,4,26,1,4,1,5],[19,7,4,27,1,4,1,5],[19,7,4,28,1,4,1,5],[19,7,4,29,2,7,1,4],[19,7,4,26,1,3,1,4],[19,7,3,25,1,4,1,5],[19,8,5,35,1,5,1,6],[19,7,3,25,1,5,1,6],[19,8,5,36,1,5,1,6],[20,5,3,22,1,2,1,3],[20,6,4,23,1,3,1,4],[20,6,4,23,1,4,1,5],[20,6,4,25,1,4,1,5],[20,7,4,26,1,4,1,5],[20,7,4,27,1,4,1,5],[20,7,4,28,1,4,1,5],[20,7,4,28,1,5,1,6],[20,7,4,30,2,7,1,4],[20,7,3,26,1,4,1,5],[20,7,4,35,1,4,1,5],[20,8,5,37,2,9,1,5],[20,8,4,32,1,5,1,6],[20,8,4,34,1,5,1,6],[21,5,3,22,1,2,1,3],[21,6,4,23,1,3,1,4],[21,6,4,23,1,4,1,5],[21,6,4,23,1,5,2,11],[21,6,4,24,1,4,1,5],[21,6,4,26,1,3,1,4],[21,6,4,25,1,4,1,5],[21,7,4,27,1,4,1,5],[21,7,4,27,1,5,1,6],[21,7,4,28,1,5,1,6],[21,7,4,29,1,5,1,6],[21,7,3,27,1,4,1,5],[21,6,4,25,1,5,1,6],[21,6,4,26,1,4,1,5],[21,8,5,37,1,5,1,6],[21,7,4,32,2,7,1,4],[21,7,4,37,1,4,1,5],[21,8,5,38,2,9,1,5],[21,8,4,33,1,5,1,6],[21,8,4,35,1,5,1,6],[22,5,3,23,1,2,1,3],[22,6,4,24,1,2,1,3],[22,6,4,26,1,2,1,3],[22,6,4,26,1,3,1,4],[22,6,4,26,1,4,1,5],[22,6,4,26,1,5,1,6],[22,7,4,28,1,4,1,5],[22,7,4,28,1,5,1,6],[22,7,4,29,1,5,1,6],[22,7,4,31,1,4,1,5],[22,7,4,30,1,6,1,7],[22,7,4,30,1,5,1,6],[22,6,4,27,1,4,1,5],[22,7,3,29,1,4,1,5],[22,7,4,36,1,4,1,5],[22,8,5,38,1,5,1,6],[22,7,4,32,2,7,1,4],[22,8,5,39,2,9,1,5],[22,7,2,26,1,5,1,6],[22,8,4,34,1,5,1,6],[22,8,4,36,1,5,1,6],[23,5,3,24,1,2,1,3],[23,6,4,26,1,2,1,3],[23,6,4,26,1,3,1,4],[23,6,4,26,1,4,1,5],[23,7,4,28,1,4,1,5],[23,7,4,28,1,5,1,6],[23,7,4,31,1,3,1,4],[23,7,4,31,1,4,1,5],[23,7,4,32,1,4,1,5],[23,7,4,33,2,7,1,4],[23,6,4,26,1,5,1,6],[23,7,3,29,1,4,1,5],[23,7,3,32,1,4,1,5],[23,8,4,34,2,9,1,5],[23,8,4,34,1,5,1,6],[23,6,4,27,1,4,1,5],[23,8,4,35,1,5,1,6],[23,8,4,36,1,5,1,6],[23,7,2,27,1,5,1,6],[23,8,3,32,1,5,1,6],[24,5,5,27,1,2,1,3],[24,5,3,25,1,2,1,3],[24,6,4,27,1,2,1,3],[24,6,4,27,1,3,1,4],[24,6,4,27,1,4,1,5],[24,6,4,28,1,5,1,6],[24,7,4,29,1,4,1,5],[24,7,4,31,1,3,1,4],[24,7,4,31,1,4,1,5],[24,7,4,32,1,4,1,5],[24,7,4,33,1,4,1,5],[24,7,3,32,1,4,1,5],[24,8,4,35,2,9,1,5],[24,8,4,35,1,5,1,6],[24,5,6,28,1,4,1,5],[24,6,4,28,1,4,1,5],[24,8,4,36,1,5,1,6],[24,8,4,37,1,5,1,6],[24,8,3,33,1,5,1,6],[24,7,4,41,1,4,1,5],[24,7,4,31,1,6,1,7],[24,9,6,51,2,11,1,6],[24,8,3,33,1,6,1,7]];
const mixed=[[23,37,292,8,[[4,34,3],[5,38,5]]],[24,37,301,8,[[4,35,3],[5,39,4],[5,40,1]]],[24,38,304,8,[[4,35,2],[5,39,6]]]];
const found=new Set();let max=0,total=0;
function test(a,k,A,B,same){
 const input=[a,k,...A,...B,same],key=input.join(" ");
 if(found.has(key))return;found.add(key);
 for(let seed=1;seed<=2;seed++){
  let result=pair(...input,seed);
  if(result && !result[2]){console.log(key,seed,...result);max=Math.max(max,result[0]);total+=result[0];return;}
 }
 throw Error("FAIL "+key);
}
for(const [a,k,n,H,l,r,u,v] of catalog){
 if(l*v-u*r!=1||k>=a||k<4||a<13||a>24||n<2||l<1||u<1)throw Error('edge');
 const types=[[n,H,1],[l,r,0],[u,v,0]];
 for(let A of types)for(let B of types)for(let same of A==B?[0,1]:[0])test(a,k,A,B,same);
}
for(const [a,b,E,k,rows] of mixed){
 let S=[];
 for(let [n,h,j] of rows)for(let i=0;i<j;i++)S.push([n,h,1]);
 if(S.length!=k||k>=a||a<13||a>24||k<4||S.reduce((z,x)=>z+x[0],0)!=b||S.reduce((z,x)=>z+x[1],0)!=E)throw Error('mixed');
 S.forEach((A,i)=>S.forEach((B,j)=>test(a,k,A,B,+(i==j))));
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
 if(k>=a||b<=2*k-2)return '';if(single(a,b,E,k))return 'single'; const B=b-k;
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
   const A=1+(r-c)*w,T=L-w, ell=Math.min(k,1+Math.floor(w/2));
   let t=2;while(t<a&&t*(L-t+1)<E)t++;
   for(let g=lo;g<=hi;g++){
    let p=w+g,Z=Math.min(g-Math.ceil(g/(t-1)),Math.max(0,E-2*(L-1)));
    let loss=Math.min(k*(k-1)*Z,(k*(k-1)-ell*(ell-1))*p);
    if(k*B*g-loss+Math.max(0,A-c*g)<=p*(E-p))return false;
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
function single(a,b,E,k){
 if(k>=a||b<=2*k-2)return false;
 const L=a+b-2,f=E-L,s=a-k;
 for(let M=k;M<b;M++){
  let B=b-M,t=a+M-2,q=1+Math.floor(f/B),h=Math.ceil(f/B);
  if(h>k)break;
  if((k-q)*h<=a-1&&a*M-t-k<=Math.floor(k*s/h)+(M-k)*(s+Math.floor((a-1)/h)))return M;
 }
 return false;
}
function classify(a,b,E,lo,hi){
 const basic=check(a,b,E,lo,hi);
 if(basic)return basic;
 for(let k=4;k<a&&b>2*k-2;k++){
  if(!scalar(a,b,E,lo,k)&&!integer(a,b,E,hi,k))continue;
  if(core(a,b,E,k))return 'extra_core';
  for(let [A,B,T,K] of mixed)if(a==A&&b==B&&E==T&&k==K)return 'mixed';
  for(let [A,K,n,H,l,r,u,v] of catalog)if(A==a&&K==k&&k*n<=b&&l*(E-k*H)>=r*(b-k*n)&&u*(E-k*H)<=v*(b-k*n))return 'marked';
 }
 return '';
}

function gcd(a,b){return b?gcd(b,a%b):a}

const counts={};let intervals=0,triples=0,tail=0;
for(let a=13;a<=24;a++)for(let b=35;b<=64;b++){
 const L=a+b-2;
 for(let E=3*b+1;E<=Math.floor(a*b*L/(3*L-5));E++){
  const r=a*b-E;
  const lo=Math.max(2*L-5,Math.floor((r-1)*L/(E+1))+1);
  let hi=Math.min((a-1)*(b-1)-1,Math.floor(r*L/E));
  if(lo>hi)continue;
  intervals++;triples+=hi-lo+1;
  let s=1;while(s<a&&(s+1)*(L-s)<=E)s++;
  let gate=E<=s*L?'positive':r%a===0||(!(a%2)&&r%(a/2)===0)?'divisible':'';
  if(!gate){
   while(hi>=lo&&hi/gcd(r,hi)<=4){hi--;tail++;}
   gate=hi<lo?'reduced':classify(a,b,E,lo,hi);
  }
  if(!gate)throw Error('uncovered '+[a,b,E,lo,hi]);
  counts[gate]=(counts[gate]||0)+1;
 }
}
console.log('coverage',JSON.stringify(counts),'intervals',intervals,'triples',triples,'reduced_tail',tail);
