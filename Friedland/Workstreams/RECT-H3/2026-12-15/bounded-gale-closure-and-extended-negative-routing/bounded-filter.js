"use strict";
function boundedCandidates(){
function projection(a,b,c,r,k){
 const K=k*(k+1)/2,L=a+b-2,S=L+2, s=2*k+1,m=k*(S-k);
 let dmin=Math.max(c+1,Math.ceil((3*(2*k*r+1)-K*(3*S-s))/(3*c-s)));
 const v=Math.floor((r*k+1)/c);
 for(let f=k;f>0;--f){
  const q=k-f,cap=K-q*(q+1)/2;
  if(cap<dmin)break;
  if((f+1)*(m-dmin)<k*r)break;
  const J=a-1+q*(a-1-q)+f*(b-f),gain=f*(b-f)+q*(a-k);
  let al=0;
  while((q+1)*al+al*(al-1)/2<dmin-f)++al;
  if(J+(f+1)*(m-dmin)-al*gain<k*r)continue;
  for(let h=al;h<=f;++h){
   const M=Math.min(cap,f+(q+1)*h+h*(h-1)/2);
   for(let i=0;i<2;i++) {
    let d=Math.min(M,Math.max(dmin,v+i));
    if(2*k*r+Math.max(1,c*d-r*k)-c*d<=J+(f+1)*(m-d)-h*gain)return true;
   }
   if(M>=v+1)break;
  }
 }
 return false;
}
let n=0, pos=0,max=[0,0,0,0],maxes=[],x=0,sigs=0,ret=[];
function coarse(a,b,c,r,k) {
 const K=k*(k+1)/2,L=a+b-2,S=L+2, s=2*k+1;
 if(c>=K||r>k*(L-k))return false;
 for(let ex=0;ex<=1;ex++){
  const D=ex?K:K-k+1; if(c>=D)continue;
  const B3=K*(3*S-s)-(ex?3*(K-k-1)*(S-2*k-2):0);
  for(let j=0;j<=1;j++){
   let d=Math.max(c+1,Math.min(D, Math.floor((r*k+1)/c)+j));
   if(3*(k+3)*(2*k*r+Math.max(1,c*d-r*k))<=(k+3)*(B3+(3*c-s)*d)-d*(K-d))return true;
  }
 }
 return false;
}
for(let a=9;a<=436;a++)for(let b=a;b<Math.max(Math.min(a-1,63)*9,(a-1)*3);b++){
let L=a+b-2;
for(let c=b+1;c<L;c++){
 n++;
 let E=Math.floor(a*b*L/(L+c)),r=a*b-E;
 let t=Math.min(a-1,Math.floor(E/L));while(t<a-1&&(t+1)*(L-t)<=E)t++;
 let d=E-t*(L-t+1);
 if(!d||t>=14&&d<=2*Math.floor(t*t/16)||a>=3*t&&t>=4&&E<=t*L)continue;
 pos++;
 let ks=[];
 for(let k=Math.max(8,Math.floor(b/9)+1);k<a;k++){if(k>=64&&b>=3*k)continue;
 if(coarse(a,b,c,r,k)&&projection(a,b,c,r,k))ks.push(k);
 }
 if(ks.length){sigs+=ks.length;x++;ret.push([a,b,c,r,t,d,ks]);let K=ks[ks.length-1];for(let [i,v] of [a,b,c,K].entries())if(v>max[i]){max[i]=v;maxes[i]=[a,b,c,r,t,d,ks]}}
}}
return {n,pos,max,maxes,x,sigs,ret}
}
if(require.main===module) {
 const {ret,...stats}=boundedCandidates();
 console.log(JSON.stringify(stats));
 if(process.argv.includes('--list')) for(const row of ret) console.log(JSON.stringify(row));
}
module.exports={boundedCandidates};
