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
  if(!Number.isInteger(D)||D%2!==parity||d.some(z=>z<1))throw Error('fixed case shape');
  const ell=list(g=>D+4+y-u[g]-u[(g+5)%6]), lmax=Math.max(...ell), den=d.reduce(lcm,1);
  const sig0=h*(8+y)+6*D*(D+4+y);
  for(let j=0;j<60;j++){
   let m0=Math.ceil((B+D)/2);while(m0%60!==j)m0++;
   const m=[m0,60], M=list(i=>plus(m,cn(u[i]))),K=list(i=>plus(m,cn(-D-u[i]))),Kmin=plus(m,cn(-D-Math.max(...u)));
   const N=list(g=>plus(sc(m,4),cn(h-u[g]-u[(g+5)%6])));
   const rates={1:[48,30,15,30,96,102],2:[30,70,50,30,70,50],4:[40,60,20,40,60,20],5:[18,33,48,63,39,27]}[h];
   const up=[],lo=[];
   for(let i of A){
    const common=Math.max(d[i]+4,lmax, Math.ceil((lmax*d[i]+2*Math.max(...n))/(Math.min(...ell)-1)));
    const lP=ell[(i+2)%6], lQ=ell[(i+3)%6];
    const Pmin=Math.max(common,Math.ceil(3*lP/(lP-n[i]))),Qmin=Math.max(common,Math.ceil(3*lQ/(lQ-n[i])));
    lo[i]=Math.max(d[i]*(Qmin+1),d[i]*(M[i][0]-Kmin[0]));
    up[i]=Math.min(d[i]*(M[i][0]-Pmin-1), d[i]*Kmin[0]);
   }
   const need=list(i=>{const g=(i+2)%6;return M[i][0]*d[i]-K[g][0]*ell[g]+N[g][0];});
   const p0=lo.slice();
   for(let k=0;k<6;k++)for(let i of A)p0[i]=Math.max(p0[i],p0[(i+5)%6]+need[i]);
   for(let i of A){chk(cn(up[i]-p0[i]),[h,D,j,"initial upper",i]);chk(cn(p0[i]-p0[(i+5)%6]-need[i]),[h,D,j,"initial signed",i]);}
   const YY=rates.map((k,i)=>[p0[i],k]);
   const sg=list(g=>{const i=(g+4)%6,z=(g+3)%6;return sub(plus(sub(sc(M[i],d[i]),YY[i]),YY[z]),sub(sc(K[g],ell[g]),N[g]));});
   let sum=sg.reduce(plus,[0,0]);if(sum[0]!==sig0-kappa*m0||sum[1]!==-60*kappa)throw Error('exact total allocation');
   const qh=list(i=>sc(YY[i],den/d[i])),ql=qh.map(x=>sub(x,cn(den)));
   const ph=list(i=>sub(sc(M[i],den),qh[i])),pl=ph.map(x=>sub(x,cn(den)));
   chk(sub(m,cn(2*(D+2))),[h,D,j,"marked"]);
   chk(sub(Kmin,cn(2*(D+2))),[h,D,j,"pair"]);
   for(let i of A){
    chk(sub(Kmin,cn(d[i]+1)),[h,D,j,"Kd",i]);
    for(const x of [ql[i],pl[i]])chk(sub(x,cn(den*Math.max(d[i]+4,lmax))),[h,D,j,"p lower",i]);
    for(const x of [qh[i],ph[i]])chk(sub(sc(Kmin,den),x),[h,D,j,"p upper",i]);
   }
   for(let g of A){
    const i=(g+4)%6,z=(g+3)%6,x=(g+1)%6,y=(g+2)%6,L=ell[g], U=n[i]+n[z];
    if(L-n[i]<2||L-n[z]<2)throw Error('slot gaps');
    const N0=sub(sc(N[g],den),plus(plus(ph[i],qh[z]),cn(2*den)));
    chk(sc(sg[g],-1),[h,D,j,g,"signed"]);
    for(let j0=0;j0<=2;j0++){
     const H=L-j0, z1=plus(sc(pl[i],n[i]-H),cn(3*H*den)),z2=plus(sc(ql[z],n[z]-H),cn(3*H*den));
     if(z1[1]>0||z2[1]>0)throw Error('rank-loss slope');
     const loss=Math.max(0,z1[0])+Math.max(0,z2[0]);
     if(j0===0){chk(cn(-loss),[h,D,j,g,'full rank']);continue;}
     chk(sub(N0,cn(loss)),[h,D,j,g,'N0',j0]);
     chk(sub(sc(K[g],j0*den),cn(loss+U*den)),[h,D,j,g,'K',j0]);
    }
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
for(let t=3;t<=4;t++){
 const rounding=1+Math.floor((3*t*(t+8)-t-8)/2);
 let lo=Math.max(3*t+8,rounding)-1,hi=4000;
 if(run(hi,t).nBad)throw Error("prelim failed "+JSON.stringify(run(hi,t)));
 while(lo+1<hi){const m=Math.floor((lo+hi)/2);if(run(m,t).nBad)lo=m;else hi=m;}
 const r=run(hi,t);if(r.nBad)throw Error('affine rays failure');records.push({...r,rounding});
}
console.log(JSON.stringify({rays:2*2*60,records},null,2));
