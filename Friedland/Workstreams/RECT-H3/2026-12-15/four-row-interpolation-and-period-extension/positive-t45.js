// Run with node. Affine classes proof for t=4,5: no bound on L.
// Arithmetic only; no claims about kernel checking or full tensor replays.
const check=(ok,...context)=>{if(!ok)throw Error(context.join(' '));};
function solve(t){
 let raw=0,oldShort=0,oldDiag=0,gone=0,bounded=0,rays=0,parities=0,compress=0;
 let minV=1e9,min4=1e9,minLow=1e9,minSlope=1e9;
 for(let a=2*t+1;a<3*t;a++)for(let d=1;d<t*(t-1);d++){
  const g=t*(t-1)-d;
  for(let n=1;n<2*g;n++){
   const A0=a-t,B0=-a*(a-2)+g+n;
   let lo=Math.max(2*a-2,d+2*t+1),hi=Infinity;
   const ineq=[[A0-t,B0+t*(a-3)],[t*(a-1)-A0,t*((a-1)*(1-a)-1)-B0],
               [A0*g-t*n,B0*g],[t+A0-A0*g+t*n,B0-B0*g-t]];
   for(const [p,k] of ineq){
    if(p>0)lo=Math.max(lo,Math.ceil(-k/p));
    else if(p<0)hi=Math.min(hi,Math.floor(k/(-p)));
    else if(k<0)hi=-1;
   }
   if(lo>hi)continue;
   let h=0;while(h<t&&(A0*(lo+h)+B0)%t!==0)h++;
   if(h===t)continue;
   lo+=h;if(lo>hi)continue;
   let step=1;while(A0*step%t!==0)step++;
   if(Number.isFinite(hi))hi-=(hi-lo)%step;
   raw++;
   const c=L=>(A0*L+B0)/t,b=L=>L+2-a;
   while(lo<=hi && c(lo)<=lo && b(lo)<=3*a){
    if(c(lo)===lo)oldDiag++;else oldShort++;
    lo+=step;
   }
   if(lo>hi){gone++;continue;}
   if(Number.isFinite(hi))bounded++;else rays++;
   // For fixed t,a,d,s,r the margin is affine in L; here its
   // nonnegative slope is verified even on bounded classes.
   for(let s=1;s<=t;s++)for(let r=2;r<Math.min(a-s,2*t);r++){
    const den=t*(t-1),delta=Math.floor((2*t-r)**2/4);
    const D=L=>(t-s)*(L-t-s+1)+d;
    const margin=L=>((a-s-r)*(b(L)-s-r)-1)*den-(D(L)+2*den)*delta;
    check(margin(lo)>=0 && margin(lo+1)>=margin(lo),'rank',t,a,d,n,s,r);
    minLow=Math.min(minLow,margin(lo));minSlope=Math.min(minSlope,margin(lo+1)-margin(lo));
    compress++;
   }
   for(const L of [lo,lo+step]){
    if(L>hi)continue;
    parities++;
    const s0=d%2===0 && t%2===0 && L%2===1?2:1;
    const N=Math.ceil(n/(t-s0)),v=c(L)-N,s=t-n+(N-1)*(t-s0);
    check(c(L)>b(L)&&b(L)>=a&&c(L)<(a-1)*(b(L)-1),'format');
    check(s0<=s&&s<t&&v>=24&&v>=4*N+6&&v>=5*N,'basic',t,a,d,n,L);
    if(d%2===1 && d>t-1)check(v>=7*N,'odd',t,a,d,n,L);
    if(N===1)check(Math.floor(d/2)>=s*(s-1)/2,'single',t,a,d,n,L);
    if(d%2===1 && d<=t-1)check(N>1,'small odd');
    minV=Math.min(minV,v);min4=Math.min(min4,v-4*N);
   }
  }
 }
 console.log(JSON.stringify({t,raw,oldShort,oldDiag,gone,bounded,rays,parities,compress,minV,min4,minLow,minSlope}));
}
solve(4);solve(5);
console.log('PASS: all remaining positive t=4 and t=5 classes including unbounded rays.');
