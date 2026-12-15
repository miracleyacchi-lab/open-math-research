// Node.js. Integer tests on the hard-coded formats and small GF(1009) model tests.
// Does not construct a full tensor Jacobian or verify the paper incidence proof.
"use strict";
const ok=b=>{if(!b)throw Error("invariant");};
const ceil=(x,y)=>Math.floor((x+y-1)/y);
const formats=[[121,12881,12976,60],[146,15856,22582,60],[179,9823,17472,64],[137,12865,16312,60],[138,17864,22953,60],[156,17846,28248,60],[185,25817,52894,60],[145,47857,66488,60],[134,119868,145091,60],[128,125874,135072,61],[162,179840,269600,64],[147,349855,500405,60]];
let clusters=0,owners=0,shared=0,perfect=0,cyclic=0;
for(const [a,b,c,s] of formats){
 const L=a+b-2,r=ceil(a*b*c,L+c),E=a*b-r,Y=E-s*L,W=s*(s-1),M=Y<W?1:Math.floor(s/2),v=ceil(c*Y,L),z=ceil(v,M);
 ok(Number.isSafeInteger(a*b*c+L+c)&&a>=2*s+1&&a<=b&&b<c&&c<(a-1)*(b-1));
 ok(s>=60&&Y>=20&&E<(s+1)*(L-s)&&v<=r-s*c&&v>Y/2&&z>10);
 ok(Y<W? L>2*W+2*Y : Y*Y+2*W*Y<=(M-1)*L*W);
 const A=Array.from({length:z},(_,i)=>{
   let m=M-(i<z*M-v?1:0),h=Math.floor(m*L/Y);
   return {m,h,k:h,n:0,endpoint:-1,mate:-1};
 });
 let left=c-A.reduce((x,t)=>x+t.h,0),cycle=left<=0;
 for(let t of A){
   let dk=left>0?1:-Math.min(-left,t.h-1);t.k+=dk;left-=dk;
 }
 ok(left===0);
 const P=[],cl=[],ends=[];
 for(let j=0;j<z;j++){
   const t=A[j],{m,k,h}=t;
   ok(k>=1&&(m===1||m>=29)&&k*Y<=m*L+Y);
   let p=Array(k).fill(W),d=k*Y-m*L;
   if(!cycle){
     if(k===h+1)p[0]+=d;
     else if(Y>=W){
       let sum=k*W+d,n=Math.floor(sum/W);ok(n>=1);
       for(let i=n;i<k;i++)p[i]=0;p[0]+=sum%W;
     } else{
       p[0]=0;let extra=W+d;
       for(let i=1;i<k;i++){let x=Math.min(extra,2*Math.floor(Y/2));p[i]+=x;extra-=x;}
       ok(extra===0);
     }
   }
   ok(p.reduce((x,y)=>x+Y+W-y,0)<=m*L);
   for(let x of p){
     ok(x===0||(x>=W&&x<=Y+W));
     if(x%2){ok(t.endpoint<0);t.endpoint=P.length;ends.push(j);}
     P.push(x);cl.push(j);
   }
   const F=(2*k+4)*s+ceil(Y,s-1)+m+3,N=r-F;
   ok(N>m*L+2*a*k+b&&N>=4*a-6&&s*L-4*s*s+2*s-Y>m*L+k+2);
   ok(4*(s+m+4*s+ceil(Y,s-1)+5)<b);
 }
 ok(P.length===c&&P.reduce((x,y)=>x+y,0)<=c*W);
 const B=Math.floor(ends.length/2);
 if(ends.length%2)P[A[ends.pop()].endpoint]++;
 for(let j of ends)P[A[j].endpoint]--;
 const order=Array.from({length:c},(_,i)=>i);
 if(B<=2)order.sort((a,b)=>Number(ends.includes(cl[a]))-Number(ends.includes(cl[b]))||a-b);
 const src1=new Int32Array(c).fill(-1),src2=new Int32Array(c).fill(-1),links=[];
 let tile=-1,room=0,lastStart=-1;
 for(let i of order){
   const j=cl[i];let x=P[i],hits=0;
   ok(x===0||x>=W);
   while(x){
     if(room===0){
       let reserve=links.length<B&&lastStart!==j;
       tile++;ok(tile<c);room=W-(reserve?2:0);if(reserve)links.push(tile);lastStart=j;
     }
     if(src1[tile]<0)src1[tile]=j;else{ok(src2[tile]<0);src2[tile]=j;}
     if(src2[tile]!==src1[tile])A[j].n++;
     let f=Math.min(room,x);ok(!(f%2));room-=f;x-=f;hits++;
   }
   ok(hits*W<=4*W+Y);
 }
 ok(links.length===B&&A.every(t=>t.n*W<=(t.k+4)*W+Y));
 // Match the two endpoint copies by transpositions, then match owner sources.
 const swap=(arr,bad)=>{
   for(let i=0;i<arr.length;i++)if(bad(i,arr[i])){
     let j=(i+1)%arr.length;
     while(i!==j&&(bad(i,arr[j])||bad(j,arr[i])))j=(j+1)%arr.length;
     ok(j!==i);[arr[i],arr[j]]=[arr[j],arr[i]];
   }
   ok(arr.every((x,i)=>!bad(i,x)));
 };
 swap(ends,(i,j)=>{let h=links[Math.floor(i/2)];return src1[h]===j||src2[h]===j;});
 const linkPoint=new Int32Array(c).fill(-1);
 for(let i=0;i<B;i++){
   let x=ends[2*i],y=ends[2*i+1];A[x].mate=y;A[y].mate=x;linkPoint[links[i]]=x;
 }
 const bad=(j,g)=>j>=0&&(j===g||A[j].mate===g);
 const sources=Array.from({length:c},(_,i)=>i);
 swap(sources,(i,g)=>bad(src1[i],cl[g])||bad(src2[i],cl[g])||bad(linkPoint[i],cl[g]));
 clusters+=z;owners+=c;shared+=B;perfect+=+(r*L===c*E);cyclic+=+cycle;
}
// Sparse model for the intrinsic restriction (2): coordinate owner spans,
// active second spans serving two owners, common exceptional flags.
function rankTest(s,m,mode){
 const a=2*s+1,b=m+6*s+1,n=m*(a+b-2),prime=1009;
 const pivots=new Map();
 function add(pairs){
   const v=new Map(pairs);
   while(v.size){
     let j=Math.min(...v.keys()),x=v.get(j);
     if(!pivots.has(j)){pivots.set(j,v);return;}
     const u=pivots.get(j),y=u.get(j);
     for(let [p,t] of v)v.set(p,t*y%prime);
     for(let [p,t] of u){let z=((v.get(p)||0)-x*t)%prime;if(!z)v.delete(p);else v.set(p,z);}
   }
 }
 for(let i=0;i<3;i++){
   const U=new Set(Array.from({length:s},(_,k)=>m+(i*s+k)%(a-m)));
   const V=new Set(Array.from({length:s},(_,k)=>m+i*s+k));
   for(let l=0;l<3;l++)if(i!==l)for(let k=0;k<s;k++)V.add(m+(3+l)*s+k);
   if(mode===2)V.add(b-1);
   const w=j=>mode===1?1:(j+1)**i;
   for(let j=0;j<m;j++){
     for(let x=m;x<a;x++)if(!U.has(x))add([[j*(a+b)+x,w(j)]]);
     for(let y=m;y<b;y++)if(!V.has(y))add([[j*(a+b)+a+y,w(j)]]);
     for(let l=0;l<m;l++)if(l!==j)add([[j*(a+b)+l,w(j)],[l*(a+b)+a+j,w(l)]]);
   }
 }
 ok(n-pivots.size===(mode===1?m*(m-1):mode===2?m:0));
}
let rankModels=0;
for(let s=6;s<=40;s+=2)for(let mode=0;mode<=2;mode++){rankTest(s,s/2,mode);rankModels++;}
console.log(JSON.stringify({formats:formats.length,clusters,owners,shared,perfect,cyclic,rankModels}));
