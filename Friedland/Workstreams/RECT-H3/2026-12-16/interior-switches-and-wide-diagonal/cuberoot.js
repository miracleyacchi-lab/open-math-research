// Exact finite-field regression of the original (not augmented) normalized tests.
// Run with node cuberoot.js. No packages or random source required.
'use strict';
const F=65521;
const mod=x=>((x%F)+F)%F;
function pow(x,k){let r=1;for(;k>0;k=Math.floor(k/2),x=mod(x*x))if(k%2)r=mod(r*x);return r}
function check(x,msg='failed'){if(!x)throw Error(msg)}
function inv(x){check(mod(x)!==0,'division by zero');return pow(x,F-2)}
const range=n=>Array.from({length:n},(_,i)=>i);
const zeros=n=>new Array(n).fill(0);
const basis=(n,i,x=1)=>{const a=zeros(n);a[i]=mod(x);return a};
function add(a,b,x=1){for(let i=0;i<a.length;i++)a[i]=mod(a[i]+x*b[i]);return a}
function elim(A,m,full=false){
 let h=0;
 for(let j=0;j<m&&h<A.length;j++){
  let i=h;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;
  [A[h],A[i]]=[A[i],A[h]];let r=A[h],k=inv(r[j]);
  for(let l=j;l<r.length;l++)r[l]=mod(k*r[l]);
  for(let s=full?0:h+1;s<A.length;s++)if(s!==h&&A[s][j]){
   let b=A[s],k=b[j];for(let l=j;l<b.length;l++)b[l]=mod(b[l]-k*r[l]);
  }h++;
 }return h;
}
function inverse(A){
 const n=A.length, B=A.map((r,i)=>r.concat(basis(n,i)));
 check(elim(B,n,true)===n,'singular matrix');return B.map(r=>r.slice(n))
}
let om=2;while(pow(om,3)!==1)om++;
function witness(ell,v,d,s,trial){
 const p=ell+v,n=d+1,K=n+s,M=Math.max(p,K+3),k=Math.floor(ell/v),w=ell%v;
 const runs=range(s).map(i=>(i===s-1?d:Math.floor((i+1)*ell/v))-Math.floor(i*ell/v));
 check(runs.at(-1)>=0);
 const extra=runs.at(-1)===0;if(extra)runs.pop();
 const eps=mod(3701+177*trial),eta=mod(3991+751*trial);
 // Diagonalize the two order-three blocks by left eigenvectors along colored paths.
 const color=zeros(v).fill(-1);
 if(w)for(let i=0;i<v;i++)if(color[i]<0){
  let j=i,c=0;while(color[j]<0){color[j]=c;c^=1;j=(j+w)%v}
 }
 let Z=[],ts=[];
 for(let h=0;h<=k+1;h++){
  const size=h===k+1?w:v;
  const pred=j=>{let i=(j-w+v)%v;return h<2&&w&&color[i]===h?i:-1};
  function depth(j){let z=0;while((j=pred(j))>=0)z++;check(z<=2);return z}
  const eigen=j=>w?pow(om,depth(j)):h===0?om:1;
  function kernel(j){
   if(h)return basis(ell,(h-1)*v+j);
   const r=zeros(ell);for(let i=j;i<k*v;i+=v)r[i]=F-1;
   if(j>=v-w)r[k*v+j-(v-w)]=F-1;return r;
  }
  for(let j=0;j<size;j++){
   let r=kernel(j),ev=eigen(j),coef=1;
   for(let i=pred(j);i>=0;i=pred(i)){
    coef=mod(coef*inv(mod(eta*(ev-eigen(i)))));add(r,kernel(i),coef)
   }
   Z.push(r);
   ts.push(mod(inv(ev)-eps*inv(3*(h+1))+mod(eps*eps)*(ts.length+1)));
  }
 }
 check(Z.length===p);while(ts.length<M)ts.push(mod(49007+ts.length+trial));
 if(!ts.every(Boolean)||new Set(ts).size<M)return false;
 // Build all M projected Y columns and W markers by true interpolation.
 let H=[1];for(const t of ts){H.push(0);for(let j=H.length-1;j>0;j--)H[j]=mod(H[j]-t*H[j-1])}
 const P=ts.map(t=>{const r=[1];for(let j=1;j<M;j++)r.push(mod(r[j-1]*t+H[j]));return r});
 const Pinv=inverse(P);
 const c=range(M).map(()=>zeros(K)),markers=[];
 c[4]=basis(K,0,pow(eps,d+1));let pos=5,l=1,j=0;
 for(let i=0;i<runs.length;i++)for(let u=0;u<runs[i];u++){
  j++;
  if(i>0&&u===0)c[pos++]=basis(K,l++,pow(eps,d+2-j));
  markers.push(pos);c[pos++]=basis(K,l++,pow(eps,d+1-j));
 }
 check(l===K-1-Number(extra)&&pos<=M&&markers.length===d);
 c[1]=basis(K,K-1);c[0]=add(basis(K,K-2),c[1],-H[1]);
 const Y=P.map(r=>r.reduce((a,x,i)=>add(a,c[i],x),zeros(K)));
 const W=markers.map(a=>Pinv[a]);
 check(W.every(r=>mod(r.reduce((x,y)=>x+y,0))===0));
 const A=[];
 for(let i=0;i<p;i++){
  const t=ts[i],dd=ts.map(x=>mod(mod(t+x)*mod(t*t+x*x)-1));
  const append=r=>A.push(r.flatMap(a=>Z[i].map(b=>mod(a*b))));
  append(Y[i]);
  for(let j=0;j<d;j++){
   const actual=W[j].reduce((a,x,h)=>add(a,Y[h],mod(x*dd[h])),zeros(K));
   let a=markers[j],formula=zeros(K);
   add(formula,c[a],pow(t,3)-1);add(formula,c[a-1],mod(t*t));add(formula,c[a-2],t);add(formula,c[a-3]);
   check(actual.every((x,h)=>x===formula[h]),'marker extraction mismatch');
   append(actual);
  }
 }
 check(A.length===p*n&&A[0].length===K*ell);
 const rank=elim(A,K*ell);
 if(rank!==Math.min(p*n,K*ell))return false;
 return {rank,rows:p*n,cols:K*ell,M,extra,final:extra?0:runs.at(-1),k,w};
}
let cases=0,rankSum=0,maxRows=0,maxCols=0,retries=0;
const counts={zero:0,short:0,k:0,k1:0,long:0,divisible:0,kIsOne:0,under:0,equal:0,over:0,selectedSubset:0};
for(let ell=2;ell<=16;ell++)for(let v=1;v<ell;v++)for(let d=1;d<=12;d++){
 const cap=Math.ceil((d+1)*v/ell);
 for(const s of new Set([1,cap,Math.max(1,cap-1)])){
  if((ell*17+13*v+7*d+3*s)%13!==0 && !(ell<=6&&d<=5))continue;
  let q;for(let trial=0;trial<8;trial++){
   q=witness(ell,v,d,s,trial);if(q)break;retries++;
  }
  check(q,'rank failed: '+[ell,v,d,s]);
  cases++;rankSum+=q.rank;maxRows=Math.max(maxRows,q.rows);maxCols=Math.max(maxCols,q.cols);
  counts[q.extra?'zero':q.final<q.k?'short':q.final===q.k?'k':q.final===q.k+1?'k1':'long']++;
  if(q.w===0)counts.divisible++;
  if(q.k===1)counts.kIsOne++;
  if(q.M>ell+v)counts.selectedSubset++;
  counts[q.rows<q.cols?'under':q.rows===q.cols?'equal':'over']++;
 }
}
for(let x of Object.values(counts))check(x>0);
console.log(JSON.stringify({field:F,omega:om,cases,rankSum,maxRows,maxCols,retries,counts}));
