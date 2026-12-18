// Exact local replay for the REP independent-third mixed receiver.
// All geometry is fixed before rank. Run with Node.js; no packages.
"use strict";
const p=1009, K=25, m=65;
const mod=x=>((x%p)+p)%p;
const check=(x,msg="assertion")=>{if(!x)throw new Error(msg)};
check(Array.from({length:30},(_,i)=>i+2).every(d=>p%d!==0),"prime");
const inv=x=>{let b=mod(x),n=p-2,y=1;check(b!==0,"pole");
  while(n){if(n&1)y=mod(y*b);b=mod(b*b);n>>=1}return y};
const vec=f=>Array.from({length:K},(_,k)=>f(k));
const add=(x,y)=>vec(k=>mod(x[k]+y[k]));
const sub=(x,y)=>vec(k=>mod(x[k]-y[k]));
const mul=(x,v)=>vec(k=>mod(x[k]*v));
const rank=cols=>{
  const e=[];
  for(const row of cols){
    const u=row.slice();
    for(const [j,v] of e){const a=u[j];if(a)for(let k=0;k<K;k++)u[k]=mod(u[k]-a*v[k])}
    const j=u.findIndex(x=>x!==0);
    if(j>=0)e.push([j,mul(u,inv(u[j]))]);
  }
  return e.length
};
const a=13,b=65,c=117,L=a+b-2,R=Math.ceil(a*b*c/(L+c)),E=a*b-R;
const sig=R*L-c*E, cyc=i=>(i+2*a)%a;
const ar=f=>Array.from({length:a},(_,i)=>f(i));
const M=ar(i=>Math.floor((i+1)*R/a)-Math.floor(i*R/a));
const ell=ar(g=>c-M[g]-M[cyc(g-1)]), N=ar(g=>R-M[g]-M[cyc(g-1)]);
const dg=ar(i=>M[i]+M[cyc(i+1)]-b), ss=ar(g=>Math.floor((g+1)*sig/a)-Math.floor(g*sig/a));
let cum=48;
const y=ar(i=>{let g=cyc(i+2);return cum+=M[i]*dg[i]-(b-M[g])*ell[g]+N[g]-ss[g]});
check(cum===48 && y.every(v=>v>=0), "source allocations");
const q=ar(i=>Math.floor(y[i]/dg[i])),r=ar(i=>y[i]%dg[i]),core=ar(i=>M[i]-q[i]-+(r[i]>0));
const g=8,i=6,j=5,w=5,d=14,rj=9, t0=36,t1=37;
check(R===513&&E===332&&E>4*L&&4*(L-3)<E&&E<5*(L-4));
check(M[i]===40&&M[j]===39&&dg[i]===d&&dg[j]===d&&r[i]===0&&r[j]===rj&&q[j]===2);
check(core[i]===35&&core[j]===36&&ell[g]===38&&b-M[g]===K&&w===d-rj);

let seed=156;
const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p};
const Q=Array.from({length:m},()=>vec(()=>next()));
// integer modification: Q(e_u)=v, Q(e_{40+u})=(37-2u)v exactly
for(let u=0;u<w;u++)Q[40+u]=Q[u].map(v=>(t1-2*u)*v);
const qv=h=>Q[h].map(mod);
check(rank(Q.map(h=>h.map(mod)))===K,"receiving map not onto");
function sec(h){
  if(h>=2*d)return qv(h+26);
  const u=h>>1;
  return h%2===0?qv(40+u):sub(qv(u),qv(40+u));
}
const bank=(W,t,x)=>[sec(x),...W.map(u=>add(mul(sec(2*u),inv(2*u-t)),mul(sec(2*u+1),inv(2*u+1-t))))];
const dList=Array.from({length:d},(_,u)=>u);
const protectedCols=dList.slice(0,w);
for(const u of protectedCols){
  check(Q[40+u].every((v,k)=>v===(t1-2*u)*Q[u][k]),"integer mark normalization");
  check(bank([u],t1,t1)[1].every(x=>x===0),"literal marked column");
}
const ranks=[];
for(let v=0;v<35;v++){
  const cols=[qv(v),...dList.map(u=>add(v===2*u?vec(()=>0):qv(2*u),v===2*u+1?vec(()=>0):qv(2*u+1)))];
  ranks.push(rank(cols));check(ranks.at(-1)===15,"literal primary divided bank");
}
for(const label of [36,37]){
  ranks.push(rank(bank(dList,t0,label)));
  check(ranks.at(-1)===15,"repeated whole secondary bank");
}
ranks.push(rank(bank(dList.slice(w),t1,38)));
check(ranks.at(-1)===10,"genuine mixed secondary bank");
check(ranks.length===38&&ranks.reduce((a,b)=>a+b,0)===565,"independent slots");
console.log(JSON.stringify({format:[a,b,c,R],sigma:sig,E,receiver:g,primary:i,secondary:j,
  K,ell:ell[g],ellStar:ell[g]-q[j]-1,sum:ranks.reduce((a,b)=>a+b,0),ranks,prime:p}));
