"use strict";
for(let m=3;m<=14;m++){
 const s=4*m-5,N=2*m+1,k=7;
 const sizes=Array.from({length:k},(_,i)=>Math.floor(s/k)+ +(i<s%k));
 const Q=Array(k).fill(0);
 for(let i=0;i<N;i++){
  const j=Array.from({length:k},(_,i)=>i).filter(i=>Q[i]<sizes[i]).sort((a,b)=>Q[a]-Q[b]||sizes[b]-sizes[a]||a-b)[0];
  if(j===undefined)throw Error("occupied");
  Q[j]++;
 }
 let margin=Infinity;
 for(let z=1;z<=N;z++){
  let dp=[0,...Array(z).fill(Infinity)];
  for(let j=0;j<k;j++){
   const next=Array(z+1).fill(Infinity);
   for(let u=0;u<=z;u++)for(let q=0;q<=Q[j]&&u+q<=z;q++)
    next[u+q]=Math.min(next[u+q],dp[u]+Math.min(z-q,2*(sizes[j]+1)));
   dp=next;
  }
  margin=Math.min(margin,dp[z]-4*z);
 }
 if(margin<0)throw Error("Hall condition");
 console.log(JSON.stringify({m,sizes,Q,margin}));
}
console.log("PASS: 12 small module profiles (arithmetic only)");
