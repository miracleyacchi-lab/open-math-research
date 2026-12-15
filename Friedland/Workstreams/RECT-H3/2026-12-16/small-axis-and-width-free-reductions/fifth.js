// node fifth.js -- exact finite checks, not a proof by enumeration.
'use strict';
const check=(x,m='arithmetic assertion')=>{if(!x)throw Error(m)};
const range=n=>Array.from({length:n},(_,i)=>i);
const sum=a=>a.reduce((u,v)=>u+v,0);
const rem=(x,n)=>((x%n)+n)%n;
const floor=(a,b)=>Math.floor(a/b);
const prodDiv=(a,b,c)=>Number(BigInt(a)*BigInt(b)/BigInt(c));
const ceil=(a,b)=>floor(a+b-1,b);
let counts={cases:0,large:0,activeSmall:0,moderate:0,alternate:0,freed:0,edges:0,boundaries:0,forbidden:0,owner5:0};
function params(a,b,t){
 const L=a+b-2,c=L+t,den=BigInt(c+L),num=BigInt(a)*BigInt(b)*BigInt(c);
 const R=Number((num+den-1n)/den),m=floor(R,a),h=R-a*m,D=2*m-b,y=t-2*D,sigma=Number(BigInt(R)*den-num);
 return {a,b,t,c,R,m,h,D,y,sigma}
}
function blocks(a,h){
 let len=[],todo=a;
 while(todo){let n=todo%3===0?3:4;len.push(n);todo-=n;check(todo>=0)}
 let B=[],u=[],add=h<=len.length?h:h<=a-len.length?h-len.length:h-a+len.length;
 for(let n of len){
  B.push(range(n).map(i=>i+u.length));
  let low=h<=len.length,high=h>a-len.length;
  let target=low?0:high?n-1:1;
  let j=Math.min(add,low||high?1:n-2);target+=j;add-=j;
  let fourth=n===4&&target>=3?1:0;
  u.push(0,target-1-fourth,1);if(n===4)u.push(fourth);
 }
 check(add===0&&sum(u)===h&&u.length===a);return {B,u}
}
function setup(P,u){
 let {a,b,m,c,R,D,sigma}=P,I=range(a);
 let M=I.map(i=>m+u[i]),d=I.map(i=>M[i]+M[(i+1)%a]-b);
 let L=I.map(i=>c-M[i]-M[(i+a-1)%a]);
 let X=I.map(i=>(b-M[i])*L[i]-R+M[i]+M[(i+a-1)%a]+floor(sigma,a)+(i<sigma%a?1:0));
 let S=I.map(i=>d[i]*M[i]);
 check(X.reduce((s,x,i)=>s+BigInt(x)-BigInt(S[i]),0n)===0n);
 return {M,d,L,X,S};
}

counts={cases:0,n5:0,even2:0,even4:0,odd:0,maxCorrection:0,minSurplus:1e12};
function offsets(a,h,D){
 if(a===5){
  let W=[null,[[0,0,1,-1,1],[0,4,3,2,1]],[[0,0,0,1,1],[4,0,1,2,3]],[[0,0,1,1,1],[0,4,3,2,1]],[[0,1,1,0,2],[2,3,4,0,1]]];
  return W[h]
 }
 const B=Math.floor(Math.sqrt(D)/3),n=floor(a,2),x=new Array(a).fill(0);
 if(a%2===0){
  for(let i=0;i<n;i++){x[2*i]=(i%2?-1:1)*B;x[2*i+1]=i%2}
  if(n%2){x[2*n-2]=0;x[2*n-1]=2}
 }else{
  for(let i=1;i<=n;i++){x[2*i]=(i%2?1:-1)*B;x[2*i-1]=(n-i+1)%2}
  if(n%2)x[4]=-2*B;
 }
 let need=h-sum(x),start=a%2,end=n-1+start;
 if(a%4===2){
  let found=false;
  for(let i=-1;i<=1&&!found;i++)for(let j=-1;j<=1&&!found;j++)
   if((B+i-j)%2!==0&&Math.abs(need-i-j)<=2*(n-2)){
    x[0]+=i;x[2*n-2]+=j;need-=i+j;found=true;
   }
  check(found);start=1;end=n-2;
 }
 for(let i=start;i<=end;i++){
  let c=Math.max(a%4===2?-2:-1,Math.min(2,need));x[2*i]+=c;need-=c
 }
 check(need===0&&sum(x)===h);
 return [x,range(a).map(i=>(i+4)%a)];
}
function run(P){
 const {a,b,t,D,h,m}=P;if(a===5&&h===0)return;
 let [u,path]=offsets(a,h,D),I=range(a),{X,d,L,M}=setup(P,u),l=a===5?3:4;
 let p=I.map(i=>range(l).map(j=>floor(M[i],l)+(j<M[i]%l?1:0)));
 let X0=X.slice(),p0=p.map(r=>r.slice());
 for(let i of I)for(let j=0;j<l;j++)X[(i+j+2)%a]-=p[i][j]*d[i];
 let C=0;
 for(let t=0;t<a-1;t++){
  let g=path[t],adj=path[t+1];C-=X[g];
  let dir=adj===(g+1)%a?1:-1,S=dir*C;
  if(dir<0)[g,adj]=[adj,g];
  if(a===5){
   let i=rem(g-3,a),j=rem(g-2,a);check(Math.abs(d[i]-d[j])===1);
   let low=-floor(2*D,3),x=low+rem((d[i]-d[j])*S-low,d[j]),v=(S-d[i]*x)/d[j];
   check(Number.isInteger(v));
   p[i][1]-=x;p[i][2]+=x;p[j][0]-=v;p[j][1]+=v;
  }else{
   let i=rem(g-4,a),j=rem(g-3,a),k=rem(g-2,a),q=Math.round(S/d[j]);
   let X=d[i]-d[j],Y=d[k]-d[j],swap=Math.abs(X)<Math.abs(Y);
   if(swap)[X,Y]=[Y,X];
   let R=S-q*d[j],x=Math.round(R/X);
   if((R-x*X)%Y!==0)x+=R/X>x?1:-1;
   let v=(R-x*X)/Y;check(Number.isInteger(v));
   if(swap)[x,v]=[v,x];
   for(let [h,r,s] of [[i,2,x],[j,1,q-x-v],[k,0,v]]){p[h][r]-=s;p[h][r+1]+=s}
  }
 }
 for(let i of I){
  check(sum(p[i])===M[i]);
  for(let j=0;j<l;j++){
   let g=(i+j+2)%a;check(p[i][j]>=L[g]&&L[g]-d[i]>=4&&Number.isSafeInteger(p[i][j]));
   X0[g]-=d[i]*p[i][j];
   counts.maxCorrection=Math.max(counts.maxCorrection,Math.abs(p0[i][j]-p[i][j]));
   counts.minSurplus=Math.min(counts.minSurplus,p[i][j]-L[g]);
  }
 }
 check(X0.every(x=>x===0));
 counts.cases++;counts[a===5?'n5':a%2?'odd':a%4===0?'even4':'even2']++;
}
for(let a of [...range(48).map(i=>i+5),61,99,100,173,501,999]){
 for(let b of [40000*a,40000*a+1,40001*a+9,50121*a,50909*a+5]){
  for(let k of [5001,5056,6009,7591,8000,9021,11001,12345,14101,15000,15001,16009,17092,18001,19502,19999,20000])
   run(params(a,b,floor(b*k,100000)))
 }
}
console.log(JSON.stringify(counts));
