// Node.js, no dependencies. Exact integer operations under 2^53 on the fixed list.
// Regression of the global packing and source matching, not a tangent matrix or a proof.
"use strict";
const ok = b=>{ if(!b) throw Error("invariant"); };
const ceil=(x,y)=>Math.floor((x+y-1)/y);
let splits=0;
for(let s=30;s<=128;s++){
  const N=s*(s-1)/2-1, dp=Array(N+1).fill(false); dp[0]=true;
  for(let j=2;j<s;j++)for(let p=N;p>=j;p--)dp[p] ||= dp[p-j];
  for(let p=0;p<=N;p++){ok(dp[p] === (p!==1 && p!==N-1));splits++;}
  // For the two omissions the block sizes 2,2,1,... leave N-1 edges across blocks.
  ok(s*(s-1)/2-2===N-1);
}
const cases=[[65,872,954,30],[92,845,1656,30],[66,872,982,30],[70,868,1089,30],[82,860,1410,30],[88,865,1585,30],[97,871,1848,30],[107,864,2109,30],[81,1695,2801,30],[65,5322,5955,30],[66,9083,9836,31],[96,11616,24621,30],[80,4338,7017,30],[67,2995,3576,30],[71,1633,2038,31],[72,883,1165,30],[65,901,987,30],[67,1141,1342,30]];
let totalTemplates=0,totalBridges=0,tinySteps=0,perfect=0,boundary=0;
const run=([a,b,c,s])=>{
 const t=s+1,L=a+b-2,r=ceil(a*b*c,L+c),E=a*b-r,J=t*L-E,W=s*(s-1),T=W-2,H=J-W,q=Math.floor(L/J),R=L%J,G=J-R,u=t*c-r,m=ceil(u*R,J),p=u*q+m,A0=q*W+R+W;
 const sigma=r*L-c*E;
 ok(a>=4&&a<=b&&b<c&&c<(a-1)*(b-1)&&t<=a&&s>=30&&s*L<E&&J>t*(t-1)&&q>=1&&G>q*W&&G<=(q+1)*W);
 ok(sigma>=0&&sigma<L+c&&c-u<q*u&&p<=c);
 perfect+=+(sigma===0);boundary+=+(G===(q+1)*W);
 const make=(n,fn)=>Array.from({length:n},(_,i)=>fn(i));
 const privateGroups=make(u,()=>[]),partner=Array(u).fill(-1);
 let free=u;
 const P=make(u,i=>{
   let l=i<m?q:q-1;for(let j=0;j<l;j++)privateGroups[i].push(free++);
   return L-(l+1)*H;
 });
 ok(free===p);
 const odd=make(u,i=>i).filter(i=>P[i]%2),B=Math.floor(odd.length/2),d=P.slice();
 for(let i=0;i<B;i++){
   let x=odd[2*i],y=odd[2*i+1];partner[x]=y;partner[y]=x;d[x]--;d[y]--;
 }
 if(odd.length%2)d[odd.at(-1)]++;
 let zneed=Math.max(0,(d.reduce((x,y)=>x+y,0)-p*T)/2);
 const singles=[],D=d.map((v,i)=>{
   let z=Math.min(zneed,ceil(v,W)); zneed-=z;for(let j=0;j<z;j++)singles.push(i);return v-2*z;
 });
 ok(zneed===0&&singles.length+B<=p);
 const pieces=make(c,()=>[]),tiny=[],big=make(40,()=>[]),other=[];
 const put=(i,used=0)=>{if(D[i]>=T){if(i>=m)big[used].push(i);else other.push(i);}else if(D[i])tiny.push(i);};
 D.forEach((v,i)=>put(i));let nt=0;
 while(tiny.length){
   const k=big.findIndex(g=>g.length);
   if(k<0&&!other.length)break;
   let x=tiny.pop(),y=k<0?other.pop():big[k].pop(),w=T-D[x];
   pieces[nt++].push([x,D[x]],[y,w]); D[x]=0;D[y]-=w;put(y,k+1);tinySteps++;
 }
 let used=0;
 D.forEach((v,i)=>{
   if(!v)return;
   if(v<T){ok(used===0); pieces[nt++].push([i,v]);return;}
   while(v){let f=Math.min(v,T-used);pieces[nt].push([i,f]);used+=f;v-=f;if(used===T){nt++;used=0;}}
 });
 ok(nt+(used?1:0)<=p);
 const F=make(c,()=>new Set()),unit=Array(c).fill(null),inc=Array(u).fill(0),total=Array(u).fill(0);
 function ordinary(j,i,w){
   F[j].add(i);if(partner[i]>=0)F[j].add(partner[i]);total[i]+=w;inc[i]++;
 }
 for(let j=0;j<p;j++){
   ok(pieces[j].length<=2&&pieces[j].reduce((x,y)=>x+y[1],0)<=T);
   for(let [i,w] of pieces[j]){ok(w>0&&!(w%2));ordinary(j,i,w);}
 }
 const unused=make(p,i=>p-1-i);
 for(let k=0;k<B;k++){
   const x=odd[2*k],y=odd[2*k+1];let pos=unused.length-1;
   while(pos>=0&&(F[unused[pos]].has(x)||F[unused[pos]].has(y)))pos--;
   ok(pos>=0);let j=unused[pos];unused[pos]=unused.at(-1);unused.pop();
   unit[j]=[x,y];for(let i of [x,y]){F[j].add(i);for(let h of privateGroups[i])F[j].add(h);}
 }
 for(let i of singles){let j=unused.pop();unit[j]=[i];ordinary(j,i,2);}
 for(let i=0;i<u;i++)ok(total[i]===d[i]&&inc[i]*W<=12*A0);
 // Complete an allowed permutation by a transposition for each newly processed row.
 let actual=make(c,i=>i);
 for(let j=0;j<c;j++)if(F[j].has(actual[j])){
    let k=(j+1)%c;
    while(k!==j&&(F[j].has(actual[k])||F[k].has(actual[j])))k=(k+1)%c;
    ok(k!==j);[actual[j],actual[k]]=[actual[k],actual[j]];
 }
 ok((new Set(actual)).size===c&&actual.every((h,j)=>!F[j].has(h)));
 ok((s+q*t+3)*W+12*A0*s<=(L-4*s)*W);
 totalTemplates+=p;totalBridges+=B;
};
cases.forEach(run);
console.log(JSON.stringify({cases:cases.length,splits,totalTemplates,totalBridges,tinySteps,perfect,boundary}));
