'use strict';
const DUMP=[{"h":1,"y":1,"kappa":2,"u":[0,0,0,0,0,1],"W":[8,4,0,2,10,12],"v":-8,"gap":[[2,3],[3,3],[4,3],[4,4],[4,4],[3,3]]},{"h":2,"y":2,"kappa":4,"u":[0,0,1,0,0,1],"W":[0,4,2,0,4,2],"v":0,"gap":[[3,4],[4,4],[4,3],[3,4],[4,4],[4,3]]},{"h":4,"y":3,"kappa":2,"u":[0,1,1,0,1,1],"W":[2,4,0,2,4,0],"v":4,"gap":[[3,4],[4,3],[3,3],[3,4],[4,3],[3,3]]},{"h":5,"y":4,"kappa":4,"u":[0,1,1,1,1,1],"W":[0,4,8,12,10,2],"v":0,"gap":[[4,4],[5,4],[4,4],[3,4],[3,3],[3,3]]}], A=[0,1,2,3,4,5], F=(n,d)=>Math.floor(n/d);
const list=f=>A.map(f), gcd=(x,y)=>y?gcd(y,x%y):x,lcm=(x,y)=>x/gcd(x,y)*y;
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],sc=(x,n)=>[x[0]*n,x[1]*n],sub=(x,y)=>plus(x,sc(y,-1)),cn=x=>[x,0],ok=x=>x[0]>=0&&x[1]>=0;
function run(B,t){
 let tested=0,nBad=0,bad=[];
 const chk=(x,name)=>{tested++;if(!ok(x)){nBad++;if(bad.length<3)bad.push([name,x]);}};
 for(const parity of [0,1]){
  const raw=3*parity+Math.floor(3*t/2)-(t%2===0?1:0),h=raw%6;
  const {u,y,kappa,W,v,gap}=DUMP.find(q=>q.h===h);
  const D=(t-y)/2,d=list(i=>D+u[i]+u[(i+1)%6]),n=d.map(z=>z+1);
  if(!Number.isInteger(D)||D%2!==parity||d.some(z=>z<2)||6*D+v<=0)throw Error('fixed case shape');
  const ell=list(g=>D+4+y-u[g]-u[(g+5)%6]), lmax=Math.max(...ell), den=d.reduce(lcm,1);
  const sig0=h*(8+y)+6*D*(D+4+y);
  for(let j=0;j<12;j++){
   let m0=Math.ceil((B+D)/2);while(m0%12!==j)m0++;
   const m=[m0,12], M=list(i=>plus(m,cn(u[i]))),K=list(i=>plus(m,cn(-D-u[i]))),Kmin=plus(m,cn(-D-Math.max(...u)));
   const N=list(g=>plus(sc(m,4),cn(h-u[g]-u[(g+5)%6])));
   const sg=list(g=>[F((g+1)*(sig0-kappa*m0),6)-F(g*(sig0-kappa*m0),6),-2*kappa]);
   const X=list(g=>plus(sub(sc(K[g],ell[g]),N[g]),sg[g]));
   let acc=[0,0];const raw=list(i=>acc=plus(acc,sub(sc(M[i],d[i]),X[(i+2)%6])));
   if(acc[0]||acc[1])throw Error('count identity');
   const low=raw.slice().sort((a,b)=>a[1]-b[1]||a[0]-b[0])[0];
   const YY=raw.map(x=>plus(sub(x,low),[F(m0*(6*D+v),12),6*D+v]));
   const qh=list(i=>sc(YY[i],den/d[i])),ql=qh.map(x=>sub(x,cn(den)));
   const ph=list(i=>sub(sc(M[i],den),qh[i])),pl=ph.map(x=>sub(x,cn(den)));
   chk(sub(m,cn(3*(D+2))),[h,D,j,"triple"]);
   for(let i of A){
    chk(sub(raw[i],low),[h,D,j,"minimum",i]);
    chk(sub(Kmin,cn(d[i]+1)),[h,D,j,"Kd",i]);
    for(const x of [ql[i],pl[i]])chk(sub(x,cn(den*Math.max(d[i]+1,3*lmax))),[h,D,j,"p lower",i]);
    for(const x of [qh[i],ph[i]])chk(sub(sc(Kmin,den),x),[h,D,j,"p upper",i]);
   }
   for(let g of A){
    const i=(g+4)%6,z=(g+3)%6,x=(g+1)%6,y=(g+2)%6,L=ell[g], U=n[i]+n[z];
    if(L-n[i]<2||L-n[z]<2)throw Error('slot gaps');
    const N0=sub(sc(N[g],den),plus(plus(ph[i],qh[z]),cn(2*den)));
    chk(sc(sg[g],-1),[h,D,j,g,"signed"]);
    chk(sub(N0,cn(8*L*den)),[h,D,j,g,"N0"]);
    chk(sub(K[g],cn(8*L+U)),[h,D,j,g,"K"]);
    const weights=[ql[i],pl[z],pl[x],ql[x],pl[y],ql[y]], marks=[d[i],d[z],d[x],d[x],d[y],d[y]];
    for(let mask=1;mask<64;mask++){
     let W=[0,0],J=0;for(let k=0;k<6;k++)if(mask&(1<<k)){W=plus(W,weights[k]);J+=marks[k];}
     chk(sub(sc(W,L-1),cn((J*L+U)*den)),[h,D,j,g,"ordinary",mask]);
    }
   }
  }
 }
 return {t,B,tests:tested,nBad,bad};
}
const records=[];
for(let t=5;t<=25;t++){
 const rounding=1+Math.floor((3*t*(t+8)-t-8)/2);
 let lo=Math.max(3*t+8,rounding)-1,hi=4000;
 if(run(hi,t).nBad)throw Error("prelim failed "+JSON.stringify(run(hi,t)));
 while(lo+1<hi){const m=Math.floor((lo+hi)/2);if(run(m,t).nBad)lo=m;else hi=m;}
 const r=run(hi,t);if(r.nBad)throw Error('affine rays failure');records.push({...r,rounding});
}
console.log(JSON.stringify({rays:21*2*12,records},null,2));

