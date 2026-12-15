// Node.js. Exact integer allocation replay. No tensor Jacobian or general proof.
"use strict";
const ok=b=>{if(!b)throw Error("invariant");};
const ceil=(x,y)=>Math.floor((x+y-1)/y);
const formats=[[198,8847,20152,60,1],[161,8927,14868,60,2],[166,8965,15674,60,3],[250,8924,28011,60,4],[124,9093,9577,60,5],[135,9125,11273,60,6],[155,9148,14331,60,7],[168,9178,16354,60,8],[152,9237,14013,60,9],[153,9279,14231,60,10],[124,9351,9852,60,11],[174,9344,17581,60,12],[135,9426,11649,60,13],[164,9440,16200,60,14],[160,9487,15653,60,15],[132,9558,11339,60,16],[124,9609,10127,60,17],[130,9646,11125,60,18],[121,9698,9740,60,19]];
let clusters=0,owners=0,shared=0,steps=0,maxchain=0;
for(const [a,b,c,s,targetY] of formats){
 const L=a+b-2,r=ceil(a*b*c,L+c),E=a*b-r,Y=E-s*L,W=s*(s-1),v=ceil(c*Y,L),kap=W+Y;
 ok(Number.isSafeInteger(a*b*c+L+c)&&a>=2*s+1&&a<=b&&b<c&&c<(a-1)*(b-1));
 ok(s>=60&&Y===targetY&&Y>=1&&Y<20&&L>2*kap&&v<=r-s*c);
 const P=[],cl=[],A=[],ends=[];
 function put(p,j){
   if(p%2){ends.push(j);p--;}
   P.push(p);cl.push(j);
 }
 let ds=0;
 for(let j=0;j<v;j++){
   let b0=Math.min(L,c*Y-j*L),d=b0%kap;
   ds+=d;A.push({mate:-1,n:0});
   for(let k=0;k<Math.floor(b0/kap);k++)put(0,j);
   if(d)put(kap-d,j);
 }
 const active=P.length;
 ok(ds*2<=c*Y&&active*1000<9*c);
 while(P.length<c){A.push({mate:-1,n:0});put(kap,A.length-1);}
 const B=ends.length/2,z=A.length;
 ok(Number.isInteger(B)&&P.reduce((x,y)=>x+y,0)===c*W-2*B);
 const src1=new Int32Array(c).fill(-1),src2=new Int32Array(c).fill(-1),links=[];
 let tile=0,room=0,fresh=active;
 function edge(i,x){
   ok(tile<c&&x>0&&x<=P[i]&&x%2===0);
   P[i]-=x;
   if(src1[tile]<0)src1[tile]=cl[i];else{ok(src2[tile]<0);src2[tile]=cl[i];}
   A[cl[i]].n++;
 }
 let T=W-(Y%2?2:0);
 for(let i=0;i<active;i++){
   let j=i,depth=0;
   while(P[j]>0&&P[j]<T){
     let x=T-P[j];if(Y%2)links.push(tile);
     edge(j,P[j]);j=fresh++;edge(j,x);
     depth++;steps++;tile++;
   }
   maxchain=Math.max(depth,maxchain);
 }
 ok(fresh<=c&&links.length<=B&&tile-links.length<=c-B);
 for(let i=0;i<c;i++){
   const j=(i+fresh)%c;
   while(P[j]){
     if(!room){
       if(links.length<B){links.push(tile);room=W-2;}else room=W;
     }
     let f=Math.min(P[j],room);edge(j,f);room-=f;
     if(!room)tile++;
   }
 }
 ok(tile===c&&links.length===B&&A.every(t=>t.n<=4));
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
 clusters+=z;owners+=c;shared+=B;
}
console.log(JSON.stringify({formats:formats.length,clusters,owners,shared,steps,maxchain}));
