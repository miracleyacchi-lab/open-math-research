// Node.js, no dependencies. Exhaustive base packet proof plus finite packing replay.
"use strict";
const ok=b=>{if(!b)throw Error("invariant");};
const ceil=(x,y)=>Math.floor((x+y-1)/y);
function permutations(x){
 const out=[];
 function visit(k){
   if(k===4){out.push(x.slice());return;}
   for(let j=k;j<4;j++){[x[k],x[j]]=[x[j],x[k]];visit(k+1);[x[k],x[j]]=[x[j],x[k]];}
 }
 visit(0);return out;
}
const S=[null,new Set(["0,0,0,0"])];
for(let n=2;n<=6;n++){
 const out=new Set();
 for(let i=1;i<n;i++)for(let u of S[i])for(let v of S[n-i]){
   const a=u.split(",").map(Number);
   for(let b of permutations(v.split(",").map(Number)))for(let j=0;j<4;j++)
     out.add(a.map((x,k)=>x+b[k]+(j===k?i*(n-i):0)).sort((x,y)=>x-y).join(","));
 }
 S.push(out);
}
ok(S.slice(1).map(x=>x.size).join(",")==="1,1,2,6,17,50");
let packetCases=0;
for(let a=0;a<=14/3;a++)for(let b=a;b<=(14-a)/2;b++){
 ok(S[6].has([1,a,b,14-a-b].sort((x,y)=>x-y).join(",")));packetCases++;
}
const rows=[[323,79476,175949,100,1],[225,119577,148130,100,1],[207,74798,79212,100,1],[206,87296,91308,100,2],[238,89614,122251,100,2],[211,92992,101757,100,3],[379,106689,286832,102,3]];
let nOwners=0,nClusters=0,tinyLists=0,zeroClusters=0,bridges=0,threeWay=0,fourWay=0;
for(const [a,b,c,s,m0] of rows){
 const L=a+b-2,r=ceil(a*b*c,L+c),E=a*b-r,Y=E-s*L,W=s*(s-1),T=W-2,v=ceil(c*Y,L),z=ceil(v,m0),K=(s-20)*L/Y+1;
 ok(Number.isSafeInteger(a*b*c+L+c)&&a<=b&&b<c&&c<(a-1)*(b-1)&&s>=100&&Y>=W&&E<(s+1)*(L-s));
 ok(m0<=s-20&&m0*L%Y<=Math.floor(m0*L/Y)*W);
 const A=Array.from({length:z},(_,j)=>{
   const m=j===0?v-(z-1)*m0:m0,h=Math.floor(m*L/Y);
   return {m,h,k:h,ep:-1,mate:-1,n:0,Z:[]};
 });
 let left=c-A.reduce((p,x)=>p+x.h,0),cycle=left<=0;ok(cycle||2*z<=c);
 for(const x of A){const dk=left>0?1:-Math.min(-left,x.h-1);x.k+=dk;left-=dk;}
 ok(left===0);
 const P=[],cl=[],ends=[];
 for(let j=0;j<z;j++){
   const {k,h,m}=A[j],p=Array(k).fill(W);
   if(!cycle){
     if(k===h+1)p[0]+=k*Y-m*L;
     else {
       const C=k*(W+Y)-m*L,n=Math.floor(C/W);
       ok(C>=0);
       if(!n){p.fill(0);p[0]=C;zeroClusters+=+(C===0);}
       else{for(let i=n;i<k;i++)p[i]=0;p[0]+=C%W;}
     }
   }
   ok(p.reduce((a,b)=>a+W+Y-b,0)<=m*L);
   for(let x of p){if(x%2){ok(A[j].ep===-1);A[j].ep=P.length;ends.push(j);}P.push(x);cl.push(j);}
   const f=(6*K+4*Y/W+5)*s+m+3,N=r-f;
   ok(f<6*L&&N>m*L+2*a*K+b&&11*s+4*L/(s-1)+5<b/4);
 }
 ok(P.length===c&&P.reduce((a,b)=>a+b,0)<=c*W);
 if(ends.length%2)P[A[ends.pop()].ep]++;
 for(let j of ends)P[A[j].ep]--;
 const B=ends.length/2;
 let need=Math.max(0,(P.reduce((a,b)=>a+b,0)-c*T)/2);
 let D=P.map((d,i)=>{
   const u=Math.min(need,ceil(d,W));need-=u;
   for(let j=0;j<u;j++)A[cl[i]].Z.push(i);
   return d-2*u;
 });ok(!need);
 const tiny=[],reg=[];
 for(let i=0;i<c;i++)if(D[i]){if(D[i]<T)tiny.push(i);else reg.push(i);}
 ok(reg.reduce((a,b)=>a+D[b],0)>=tiny.length*T);
 const takes=Array.from({length:c},()=>[]);
 let idx=0,tile=0,room=T;
 function put(i,n){
   while(n){let f=Math.min(n,room);takes[tile].push([i,f]);n-=f;room-=f;if(!room){room=T;tile++;}}
 }
 function feed(limit){
   while(limit&&idx<reg.length){const i=reg[idx],f=Math.min(limit,D[i]);put(i,f);D[i]-=f;limit-=f;if(!D[i])idx++;}
 }
 for(let i of tiny){feed(T);put(i,D[i]);}
 feed(c*W);ok(tile+(room!==T?1:0)<=c);
 const touch=takes.map(l=>Array.from(new Set(l.map(e=>e[0])),i=>cl[i]));
 for(let t=0;t<c;t++){
   ok(touch[t].length<=3);
   for(let j of touch[t])ok(touch[t].filter(k=>j===k).length<=2);
   threeWay+=+(touch[t].length===3);
 }
 const kind=new Int32Array(c).fill(-1);
 const U0=Array.from({length:c},(_,i)=>c-1-i);
 for(let i=0;i<B;i++){
   const x=ends[2*i],y=ends[2*i+1];A[x].mate=y;A[y].mate=x;
   let j=U0.length-1;
   while(j>=0&&(touch[U0[j]].includes(x)||touch[U0[j]].includes(y)))j--;
   ok(j>=0);kind[U0[j]]=x;U0[j]=U0.at(-1);U0.pop();
 }
 // Place the free units by pool plus one switching step, since each slot bans at most one cluster.
 const slots=Array.from({length:c},(_,i)=>i).filter(i=>kind[i]<0);
 const no=slots.map(i=>touch[i].find(j=>touch[i].filter(k=>k===j).length===2)??-1);
 const assigned=new Int32Array(slots.length).fill(-1);
 let at=0;
 for(let j=0;j<z;j++)for(let i of A[j].Z){
   if(no[at]===j){
     let p=at+1;
     while(p<slots.length&&no[p]===j)p++;
     if(p<slots.length){[slots[at],slots[p]]=[slots[p],slots[at]];[no[at],no[p]]=[no[p],no[at]];}
     else{
       p=at-1;while(p>=0&&(no[p]===j||cl[assigned[p]]===j))p--;
       ok(p>=0);assigned[at]=assigned[p];assigned[p]=i;at++;continue;
     }
   }
   assigned[at++]=i;
 }
 ok(at<=slots.length);
 for(let p=0;p<at;p++){ok(assigned[p]>=0&&no[p]!==cl[assigned[p]]);touch[slots[p]].push(cl[assigned[p]]);fourWay+=+(touch[slots[p]].length===4);}
 for(let i=0;i<c;i++){
    for(let j of touch[i])ok(touch[i].filter(k=>k===j).length<=2);
    for(let j of new Set(touch[i]))A[j].n++;
 }
 ok(A.every(x=>x.n<=5*x.k+4*Y/W+5));
 const bad=(i,g)=>{
   let j=cl[g],k=kind[i];
   if(k>=0&&(j===k||A[k].mate===j))return true;
   return touch[i].some(x=>x===j||A[x].mate===j);
 };
 const perm=Array.from({length:c},(_,i)=>i);
 for(let i=0;i<c;i++)if(bad(i,perm[i])){
   let j=(i+1)%c;while(j!==i&&(bad(i,perm[j])||bad(j,perm[i])))j=(j+1)%c;
   ok(j!==i);[perm[i],perm[j]]=[perm[j],perm[i]];
 }
 ok(perm.every((j,i)=>!bad(i,j))&&new Set(perm).size===c);
 nOwners+=c;nClusters+=z;tinyLists+=tiny.length;bridges+=B;
}
console.log(JSON.stringify({packetCases,formats:rows.length,nOwners,nClusters,tinyLists,zeroClusters,bridges,threeWay,fourWay}));
