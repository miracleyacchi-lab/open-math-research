// Node.js, no external dependencies. See UPPER47.md.
import {createHash} from 'node:crypto';
function core(a,b,E,k){
 if(k>=a||b<=2*k-2)return ''; const B=b-k;
 for(let t=0;t<=a+k-2;t++){
  const H=E-t,h=Math.ceil(H/B),T=Math.floor(B/h);
  if(h<2||T<k)continue;
  const p=a-Math.ceil(((a-1)*k-t)/T);
  if(p<k||p>=a||(p-1)*k<t||p+k-1<t)continue;
  if(h+(h-1)*Math.max(0,k-h)<=p)return "higher";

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

function cheap(a,b,E,lo,hi,s){
 for(let k=3;k<=Math.min(a-1,16);k++)
  if(scalar(a,b,E,lo,k)&&core(a,b,E,k))return k;
 return 0;
}
function concentration(a,b,E,c,s){
 if(s<4)return 0;
 const L=a+b-2,W=s*(s-1),Y=E-s*L,kp=Y+W,r=a*b-E;
 if(!(Y>0&&Y<L-s*(s+1)&&c>L&&2*kp<c))return 0;
 const v=Math.ceil(c*Y/L),x=v*L-c*Y;
 if(!(0<=x&&x<L&&v<=r-s*c))throw Error('budget');
 for(let m=1;m<=s+1;m++){
   let h=Math.ceil(v/m),last=v-m*(h-1),K=Math.ceil(m*L/kp),K0=Math.ceil((last*L-x)/kp);
   if((h-1)*K+K0>c)continue;
   let N=r-K*s-m-kp-3;
   if(6*K+2*Math.floor(kp/2)+1>=c)continue;
   if(a<3*s+m||kp*s+9>(a-s-m)*(b-s-m))continue;
   if(N<4*a-6||N<=m*L+2*a*K+b)continue;
   if(2*s*(L-2*s+1)-E<=(K-2)*kp+K)continue;
   return m;
 }
 return 0;
}
function submax(a,b,r){
 let e=0;
 while(e+1<a&&(e+1)*(a+b-e-1)<=r)e++;
 return e;
}
function armbound(a,b,E,H,m){ // first projection rank lower bound
 const B=b-1;
 let d=Math.ceil(E/(2*B)),k=Math.floor(a/d);
 if(k<2||Math.floor(E/d)<=B)return Math.max(0,m-B);
 let q=Math.floor(E/d),z=E-q*d;
 function hmin(M,u,k){
  let p=u+k*M, q=k*M*(u-B+M);
  let h=Math.ceil((p-Math.sqrt(p*p-4*q))/2);
  if(!Number.isSafeInteger(h)||h<0||h>u||h*h-p*h+q>0||(h-1)*(h-1)-p*(h-1)+q<=0)throw Error("root");
  return h;
 }
 let lo=0,hi=Math.min(m,B),best=0;
 while(lo<=hi){
  let M=(lo+hi)>>1;
  let l=a-d*k;let t=(d-z)*hmin(M,q,k)+(z?hmin(M,q+1,k)*z:0);
  if(l>0) {
   let extra=hmin(M,q,k+1)-hmin(M,q,k),more=z?hmin(M,q+1,k+1)-hmin(M,q+1,k):0;
   t+=more>=extra?more*Math.min(l,z)+extra*Math.max(l-z,0):extra*Math.min(l,d-z)+more*Math.max(l-d+z,0);
  }
  if(t<=H){best=M;lo=M+1}else hi=M-1;
 }
 return m-best;
}
function contact(a,b,E,c){
 const r=a*b-E,L=a+b-2,D=c-L,sig=r*L-c*E,A=a-1,B=b-1,K=Math.ceil(E/B);
 const emax=submax(A,B,r-1);
 if(!(r>=(2*L)&&E>3*b&&D>0&&sig>=0&&sig<L+c))throw Error('contact input');
 for(let m=1;m<L;m++){
  let w=L-m,del=Math.max(0,Math.min(m,B)+K-2-B);
  let H=Math.min(E-1,Math.floor((r*m-1-sig-(m-del)*(E-w))/(D+del)));
  let g=Math.max(1,E-H-w);
  if(H<m)continue;
  let e=Math.floor(H*w/g)+1, s=Math.ceil((H+e)/m);
  if(s<=a&&e<a&&e*(a+b-e)<=r-s&&Math.ceil((H+e)/s)<=b-s)continue;
  let n1=armbound(a,b,E,H,m),n2=armbound(b,a,E,H,m);
  if(n1>A||n2>B)continue;
  let t=Math.min(m,Math.ceil(emax*g/(L-m))-1);
  function rank(t,x,y){
    let i=Math.min(t,x),j=Math.min(t,y),u=i+j-t;
    return i*j-u*(u-1)/2;
  }
  if(t>0){
   let T= n1+n2<m?Math.min(rank(t,n1,m-n1),rank(t,m-n2,n2)):rank(t,n1,n2);
   let e1=Math.floor(t*(L-m)/g)+1;
   if(e1<=emax&&e1<=T-H+m)continue;
  }
  return false;
 }
 return true;
}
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

const seen=new Map();
function witness(a,k,A,B,same){
 const z=[a,k,...A,...B,same], key=z.join(',');
 if(seen.has(key))return seen.get(key);
 for(let seed=1;seed<=4;seed++){
  const r=pair(...z,seed);
  if(r && r[2]===0){
   if(r[1]>=5000)throw Error('oversized');
   const row=[...z,seed,...r];seen.set(key,row);return row
  }
 }
 seen.set(key,null);return null;
}
const used=new Map(),marked=[];
function mark(a,b,E,hi,s){
 const k=s===1?5:6,n=4,u=b-n*k;
 if(k>=a||b<=2*k-2||u<1||a*b-E<2*(a+b-2)||!integer(a,b,E,hi,k))return false;
 for(let H=Math.floor((E-u)/k);H>0&&H*k+u*k>=E;H--){
  if(H>k*n+a-k-1)continue;
  let q=Math.floor((E-k*H)/u),v=E-k*H-q*u;
  if(v<0||v>=u||q<1||q+(v>0)>k)continue;
  let T=[[n,H,1,k],[1,q,0,u-v]];
  if(v)T.push([1,q+1,0,v]);
  let ok=true, rows=[];
  for(let x of T)for(let y of T)for(let same of x===y?(x[3]>1?[1,0]:[1]):[0]){
    if(!ok)break;
    const rec=witness(a,k,x.slice(0,3),y.slice(0,3),same);
    if(!rec)ok=false;else rows.push(rec);
  }
  if(ok){
    for(let z of rows)used.set(z.slice(0,9).join(','),z);
    marked.push([a,b,E,hi,k,H,q,v]);return [k,H];
  }
 }
 return false;
}

function gcd(a,b){return b?gcd(b,a%b):a}
const hash=createHash('sha256');
const counts={},summaries={};
const mode=process.argv[2]||'';
let intervals=0,triples=0,tails=0,alltriples=0;
function save(a,b,E,lo,top,hi,gate,k=0,p=0){
 let row=[a,b,E,lo,top,hi,gate,k,p].join(',')+'\n';
 hash.update(row);
 if(mode==='--manifest')process.stdout.write(row);
 intervals++;triples+=top-lo+1;tails+=top-hi;
 const v=(counts[gate]??=[0,0]);
 v[0]++;v[1]+=hi-lo+1;
 if(k){let label=gate+':'+k;summaries[label]=(summaries[label]||0)+1}
}
for(let a=25;a<=47;a++)for(let b=a;b<4*a;b++){
 const L=a+b-2,amax=(a-1)*(b-1)-1;
 alltriples+=Math.min(amax,Math.floor(a*b*L/(3*b+1))-L)-(2*L-5)+1;
 for(let E=3*b+1;E<=Math.floor(a*b*L/(3*L-5));E++){
   const r=a*b-E;
   const lo=Math.max(2*L-5,Math.floor((r-1)*L/(E+1))+1);
   const top=Math.min(amax,Math.floor(r*L/E));
   if(lo>top)continue;
   let hi=top,s=Math.floor(E/L);
   if((s+1)*(L-s)<=E || E===s*L){save(a,b,E,lo,top,hi,'positive');continue}
   if(r%a===0 || (!(a%2)&&r%(a/2)===0)){save(a,b,E,lo,top,hi,'divisible');continue}
   while(hi>=lo&&hi/gcd(r,hi)<=4)hi--;
   if(hi<lo){save(a,b,E,lo,top,hi,'tail-only');continue}
   const m=concentration(a,b,E,hi,s);
   if(m){save(a,b,E,lo,top,hi,'concentration',m);continue}
   const k=cheap(a,b,E,lo,hi,s);
   if(k){save(a,b,E,lo,top,hi,'higher',k);continue}
   if(contact(a,b,E,hi)){save(a,b,E,lo,top,hi,'contact');continue}
   const z=mark(a,b,E,hi,s);
   if(!z)throw Error('uncovered '+[a,b,E,lo,hi,s]);
   save(a,b,E,lo,top,hi,'marked',...z);
 }
}
if(alltriples!==triples||Object.values(counts).reduce((t,x)=>t+x[1],tails)!==triples)
 throw Error('bad census');
const certificates=Array.from(used.values()).sort((r,s)=>{
 for(let i=0;i<9;i++)if(r[i]!=s[i])return r[i]-s[i];return 0;
});
const fanText=certificates.map(r=>r.join(',')+'\n').join('');
if(mode==='--certificates')process.stdout.write(fanText);
if(!mode){
 console.log(JSON.stringify({intervals,triples,tails,counts,summaries}));
 console.log('manifest',hash.digest('hex'));
 console.log('marked',JSON.stringify(marked));
 console.log('systems',certificates.length,'peak columns',Math.max(...certificates.map(r=>r[10])),
   'peak rows',Math.max(...certificates.map(r=>r[11])),'max seed',Math.max(...certificates.map(r=>r[9])));
 console.log('certificates',createHash('sha256').update(fanText).digest('hex'));
 console.log('PASS: every interval covered');
}
