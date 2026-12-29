'use strict';
// Symbolic affine verification: for each gap t=3..25 and each m modulo 10,
// replace m by m0+10 k, k>=0, and check both coefficients in exact integer units.
const A=[0,1,2,3,4], F=(n,d)=>Math.floor(n/d);
const list=f=>A.map(f), all=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const gcd=(x,y)=>y?gcd(y,x%y):x, lcm=(x,y)=>x/gcd(x,y)*y;
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]], scale=(x,n)=>x.map(k=>k*n),
sub=(x,y)=>plus(x,scale(y,-1)), cn=x=>[x,0];
const sum=xs=>xs.reduce(plus,[0,0]), ok=x=>x[0]>=0&&x[1]>=0;
function run(B,t0=3,t1=25){
 let count=0,checks=0,worst=Infinity,bad=[];
 const chk=(x,msg,d=1)=>{checks++;worst=Math.min(worst,x[0]/d);if(!ok(x))bad.push([msg,x[0]/d,x[1]/d]);};
 for(let t=t0;t<=t1;t++)for(let bbase of [0,1]){
  const y=(2*bbase+t)%4,h=y||4,D=(t-h)/2;
  if(!Number.isInteger(D)||D<0)throw Error("type");
  const u=list(i=>F((i+1)*h,5)-F(i*h,5)), d=list(i=>D+u[i]+u[(i+1)%5]);
  const n=d.map(x=>x+1), l=list(g=>D+h+3-u[g]-u[(g+4)%5]), Kcap=2*(D+u.slice().sort((a,b)=>b-a)[0]+u.slice().sort((a,b)=>b-a)[1]);
  if(Math.min(...d)<1)throw Error("d");
  const den=d.reduce(lcm,1), v=[0,-4,-1,1,2][h];
  const sigma0=h*(h+6)+5*D*(D+h+3), lm=Math.max(...l);
  for(let j=0;j<10;j++){
   count++;
   let m0=Math.ceil((B+D)/2);while(m0%10!==j)m0++;
   const m=[m0,10], b=plus(scale(m,2),cn(-D)); const ttag=[t,h,D,j];
   const M=list(i=>plus(m,cn(u[i]))), K=list(g=>sub(b,M[g])), Kmin=plus(m,cn(-D-Math.max(...u)));
   const N=list(g=>plus(scale(m,3),cn(h-u[g]-u[(g+4)%5])));
   const sg=list(g=>[F((g+1)*(sigma0-h*m0),5)-F(g*(sigma0-h*m0),5),-2*h]);
   const X=list(g=>plus(sub(scale(K[g],l[g]),N[g]),sg[g]));
   let acc=[0,0];const raw=list(i=>acc=plus(acc,sub(scale(M[i],d[i]),X[(i+2)%5])));
   if(acc[0]!==0||acc[1]!==0)throw Error("raw final");
   const low=raw.slice().sort((a,b)=>a[1]-b[1]||a[0]-b[0])[0];
   raw.forEach((q,i)=>chk(sub(q,low),[...ttag,"minimum",i]));
   const c=raw.map(x=>sub(x,low)), off=[F(m0*(5*D+v),10),5*D+v], yy=c.map(a=>plus(a,off));
   const qu=yy.map((y,i)=>scale(y,den/d[i])), ql=qu.map(q=>sub(q,cn(den)));
   const pu=list(i=>sub(scale(M[i],den),qu[i])), pl=pu.map(q=>sub(q,cn(den)));
   for(let i of A){
    chk(sub(Kmin,cn(Kcap)),[...ttag,"geometry Kcap",i]);
    const threshold=Math.max(3*lm,d[i]+1);
    for(let row of [ql[i],pl[i]])chk(sub(row,cn(threshold*den)),[...ttag,"normal lower",i],den);
    for(let row of [qu[i],pu[i]])chk(sub(scale(Kmin,den),row),[...ttag,"normal upper",i],den);
   }
   for(let g of A){
    const i=(g+3)%5,z=(g+2)%5,x=(g+1)%5,L=l[g], Bsplit=n[i]+n[z], htag=[...ttag,g];
    const ga=L-n[i], gb=L-n[z], ex=(h===1&&g===0);
    if(ga<(ex?1:2)||gb<2)throw Error("gap");
    const MA=ex?pu[i]:[0,0];
    const N0=sub(scale(N[g],den),plus(plus(pu[i],qu[z]),cn(2*den)));
    chk(scale(sg[g],-1),[...htag,"signed"]);
    chk(sub(N0,plus(MA,cn(6*L*den))),[...htag,"empty N0"],den);
    chk(sub(K[g],cn(6*L+Bsplit)),[...htag,"empty K"]);
    chk(sub(scale(K[g],2*den),plus(MA,cn((6*L+Bsplit)*den))),[...htag,"empty 2K"],den);
    const weights=[ql[i],pl[z],pl[x],ql[x]], costs=[d[i],d[z],d[x],d[x]];
    for(let mask=1;mask<16;mask++){
     let used=[0,0],loss=0;for(let k=0;k<4;k++) if(mask&(1<<k)){used=plus(used,weights[k]);loss+=costs[k];}
     chk(sub(sub(scale(used,L-1),MA),cn((loss*L+Bsplit+6*L)*den)),[...htag,"nonempty",mask],den);
    }
   }
  }
 }
 return {B,count,checks,worst,nBad:bad.length,bad:bad.slice(0,30)};
}

const cohorts=[];
for(let t=3;t<=25;t++){
 const rounded=1+Math.floor((5*t*(t+6)-t-6)/2);
 const max=Math.max(5,3*t+8,rounded);
 let lo=max-1,hi=2000;
 while(lo+1<hi){const q=Math.floor((lo+hi)/2);if(run(q,t,t).nBad)lo=q;else hi=q;}
 const x=run(hi,t,t);
 if(x.nBad)throw Error("symbolic bounds failed");
 cohorts.push({t,provedFrom:hi,roundingFrom:rounded,slopeChecks:x.checks,minSlack:x.worst});
}
console.log(JSON.stringify({cohorts,totalChecks:cohorts.reduce((s,c)=>s+c.slopeChecks,0)},null,2));

