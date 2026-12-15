// node transport.js -- exact finite checks, not a proof by enumeration.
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
function run(P){
 let {a,b,t,c,m,h,D,y}=P;counts.cases++;
 if(t<=256&&(P.R===ceil(a*(2*b+t),4)||h===0)){counts.alternate++;return}
 if(t===1){check(a>=10000);counts.alternate++;return}
 if(a===5){
  counts.owner5++;
  if(h===0||P.R===ceil(a*(2*b+t),4))return;
  let W=[null,[[0,0,1,-1,1],[0,4,3,2,1]],[[0,0,0,1,1],[4,0,1,2,3]],[[0,0,1,1,1],[0,4,3,2,1]],[[0,1,1,0,2],[2,3,4,0,1]]];
  const [u,p]=W[h],{d,L}=setup(P,u);
  for(let g=0;g<5;g++)for(let i=0;i<5;i++)if(g!==i&&g!==(i+1)%5)check(L[g]>=d[i]+2);
  for(let i=1;i<5;i++){
   let z=range(5).filter(j=>![j,(j+1)%5].some(x=>x===p[i]||x===p[i-1]));
   check(z.length===2&&Math.abs(d[z[0]]-d[z[1]])===1)
  }return;
 }
 if(t<=256&&a>=265){
  counts.activeSmall++;let u=[];
  if(y===2&&D>=1){
   let n=floor(a,4);for(let i=0;i<n;i++){u.push(...new Array(i?1:h-n+1).fill(1));u.push(...new Array(i?1:a-h-n+1).fill(0))}
  }else if(y===4&&D>=0){
   for(let i=0;i<floor(24*a,100);i++)u.push(0,2,1,1);
   for(let i=0;i<a-h;i++)u.push(1,0);
   while(u.length<a)u.push(1);
  }else{
   let min=Math.min(h,a-h);
   for(let i=0;i<min;i++)u.push(1,0);
   while(u.length<a)u.push(2*h>a?1:0)
  }
  check(u.length===a&&sum(u)===h);
  let {M,d,L,X}=setup(P,u),cls=[...new Set(d.filter(x=>x>0))].sort((x,y)=>x-y);
  check(Math.min(...d)>=0&&Math.max(...d)+2<=Math.min(...L));
  for(let j=0;j<cls.length;j++){
   let f=cls[j],z=d.filter(v=>v===f).length; check(100*z>=23*a&&f===cls[0]+j);
   let n=sum(M.map((m,i)=>d[i]===f?m:0)),T=sum(X);
   for(let x of X){let q=prodDiv(n,x,T);check(q*100>7*m+14000&&q*10<32*m-1400)}
  }return;
 }
 let {B,u}=blocks(a,h),{M,d,L,X,S}=setup(P,u);
 check(Math.min(...d)>=1);
 for(let g=0;g<a;g++)for(let i=0;i<Math.min(a,12);i++)if(g!==i&&g!==(i+1)%a)check(L[g]>=d[i]+2);
 check(4*Math.max(Math.max(...S)-Math.min(...X),Math.max(...X)-Math.min(...S))<=25*m);
 if(t<=256){counts.moderate++;check(31<=a&&a<265&&60<=D&&D<=128);return}
 counts.large++;
 let pos=[],neg=[],ord=[],r=0,system=[],out=[],inflow=[],F0=Number((245n*BigInt(D)*BigInt(m)+50n)/100n);
 for(let U of B){let rho=sum(U.map(i=>S[i]-X[i]));(rho>0?pos:neg).push([U,rho])}
 while(pos.length||neg.length){
  let [U,rho]=(r>0?neg:r<0?pos:pos.length?pos:neg).pop();r+=rho;check(Math.abs(r)<=25*m);ord.push(U);out.push(F0+r);
 }
 check(r===0);
 let q=[],A=new Array(a).fill(0),C=A.slice(),Y=X.slice();
 function add(i,g,p){
  check(Number.isSafeInteger(p)&&p>0&&g!==i&&g!==(i+1)%a);
  check(L[g]>=d[i]+2);
  if(p<3*L[g])counts.freed++;
  check(p>=3*L[g]||(p>=L[g]&&p-ceil(p*(d[i]+1),L[g])>=3));
  A[i]+=p;C[g]+=d[i]*p;counts.edges++;
 }
 for(let j=0;j<ord.length;j++){
  let U=ord[j],v=U.length,F=out[j],r=d[U[0]],W=F;
  check(d[U[1]]===r+1);
  for(let i of U.slice(2)){q[i]=floor(F+floor(v*d[i],2),v*d[i]);W-=q[i]*d[i]}
  let c=rem(W,r),b0=v*(r+1);
  q[U[1]]=c+r*floor(F-c*b0+floor(r*b0,2),r*b0);
  q[U[0]]=(W-(r+1)*q[U[1]])/r;
  for(let o=0;o<v;o++){
   let i=U[o],g=U[(o+2)%v],p=M[i]-q[i];check(52*m<100*q[i]&&100*q[i]<92*m);
   add(i,g,p);Y[g]-=d[i]*p;
  }
 }
 for(let j=0;j<ord.length;j++){
  counts.boundaries++;
  let U=ord[j],V=ord[(j+1)%ord.length],i=U[0],k=U[1],r=d[i];
  for(let h of U.slice(2)){
   let use=V.filter(g=>g!==(h+1)%a);counts.forbidden+=V.length-use.length;
   for(let l=0;l<use.length;l++){
    let g=use[l],p=floor(q[h],use.length)+(l<q[h]%use.length?1:0);
    add(h,g,p);Y[g]-=d[h]*p
   }
  }
  let W=sum(V.map(g=>Y[g]));
  check(W===q[i]*r+q[k]*(r+1));
  let Q=V.map(g=>{let x=prodDiv(q[k],Y[g],W);return x-rem(x-Y[g],r)});
  let left=(q[k]-sum(Q))/r;check(Number.isInteger(left)&&left>=0&&left<V.length);
  V.forEach((g,l)=>{let p=Q[l]+(l<left?r:0);add(k,g,p);add(i,g,(Y[g]-(r+1)*p)/r)});
 }
 check(A.every((x,i)=>x===M[i])&&C.every((x,i)=>x===X[i]));
}
for(let a of [...range(36).map(i=>i+5),63,127,264,265,334,501,1000]){
 for(let b of [40000*a,40000*a+1,41007*a+17]){
  for(let t of [1,2,37,86,123,157,204,231,255,256,257,300,511,1025,floor(b,200),floor(b,70),floor(b,40),floor(b,20)])run(params(a,b,t));
 }
}
console.log(JSON.stringify(counts));
