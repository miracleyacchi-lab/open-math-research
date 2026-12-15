// Exact arithmetic and intrinsic finite-field restriction model; not a tensor Jacobian.
"use strict";
const check=b=>{if(!b)throw Error("invariant");};
const rows=[["130","53099872","60759664","60","37"],["155","35039882","54680777","60","39"],["134","145999868","156899408","64","43"],["172","331799830","476463910","70","48"],["258","654999744","1025024387","100","77"]];
for(const row of rows){
  const [a,b,c,s,m]=row.map(BigInt),L=a+b-2n,r=(a*b*c+L+c-1n)/(L+c),E=a*b-r,Y=E-s*L,W=s*(s-1n);
  check(4n<=a&&a<=b&&b<c&&c<(a-1n)*(b-1n)&&W<=Y&&E<(s+1n)*(L-s));
  check(s>=60n&&m>s/2n&&m<=s-20n&&m*L%Y<=(m*L/Y-1n)*W);
  check(Y*Y+2n*W*Y>(s-20n)*L*W);
  for(let k=1n;k<=s/2n;k++)check(k*L%Y>(k*L/Y-1n)*W);
}
let residual=0;
for(let i=0n;i<200n;i++){
 const s=100n,p=130n,Q=211n,n=10000000n+999983n*i,a=Q*s+p,L=Q*n,b=L+2n-a,c=Q*(b-n),r=a*(b-n),Y=p*n,J=(Q-p)*n,W=s*(s-1n);
 check(a<=b&&b<c&&c<(a-1n)*(b-1n)&&r*(L+c)===a*b*c&&a*b-r===s*L+Y&&J>s*(s+1n));
 check(Y*Y+2n*W*Y>(s-20n)*L*W&&J-L%J>3n*W);
 for(let d=1n;d<=s/50n;d++)check(J-d*L%J>(d*L/J+1n)*(s+1n-d)*(s-d));
 for(let m=1n;m<=s-20n;m++)check(m*L%Y>(m*L/Y)*W);
 residual++;
}
let bounds=0;
for(let s=60;s<=130;s++)for(let e=0;e<25;e++){
 const M=s-20,W=s*(s-1),a=2*s+1+((1709*e+679*s)%W),m=1+((1117*e+89*s)%M);
 const b=Math.max(a,W)+((193*e+487*s)%W),L=a+b-2;
 if(L<=W+s*(s+1)+1)continue;
 const Y=W+Math.floor((L-W-s*(s+1)-1)*(e%9)/9);
 const K=M*L/Y+1,D=(2*K+Y/W+4)*s+m+3,N=a*b-s*L-Y-D;
 check(Y>=W&&Y<L&&D<2*L&&s+m+(4+Y/W)*s+5<b/4);
 check(N>m*L+2*a*K+b&&N>=4*a-6&&s*L-4*s*s+2*s-Y>m*L+K+2);
 let ell=Math.max(3,Math.ceil((a-m)/(a-s-m)));
 if(m>=4)check(ell-1<=m/2);
 bounds++;
}
// A coordinate realization of subspace (2) with ell=4, rather than three.
// At a=121,m=40,s=60 its first-axis complement has 21 coordinates.
// Using only three owners necessarily leaves 18 common first directions.
function rankModel(owners,s,m){
 const a=2*s+1,d=a-m,b=m+8*s+1,n=m*(a+b-2),prime=1009,pivots=new Map();
 function add(entries){
   const v=new Map(entries);
   while(v.size){
     let j=Math.min(...v.keys()),x=v.get(j);
     if(!pivots.has(j)){pivots.set(j,v);return;}
     const u=pivots.get(j),y=u.get(j);
     for(let [p,t] of v)v.set(p,t*y%prime);
     for(let [p,t] of u){let z=((v.get(p)||0)-x*t)%prime;if(!z)v.delete(p);else v.set(p,z);}
   }
 }
 for(let i=0;i<owners;i++){
    const own=new Set(Array.from({length:d-s},(_,k)=>m+((d-s)*i+k)%d));
    const V=new Set(Array.from({length:s},(_,k)=>m+i*s+k));
    for(let j=0;j<m;j++){
       let wt=1;for(let j0=0;j0<i;j0++)wt=wt*(j+1)%prime;
       for(let x of own)add([[j*(a+b)+x,wt]]);
       for(let y=m;y<b;y++)if(!V.has(y))add([[j*(a+b)+a+y,wt]]);
       for(let l=0;l<m;l++)if(l!==j){
          let wt2=1;for(let j0=0;j0<i;j0++)wt2=wt2*(l+1)%prime;
          add([[j*(a+b)+l,wt],[l*(a+b)+a+j,wt2]]);
       }
    }
 }
 return n-pivots.size;
}
check(rankModel(3,60,40)===40*18);
check(rankModel(4,60,40)===0);
console.log(JSON.stringify({strictBeyondOldCap:rows.length,residualPerfect:residual,estimateSamples:bounds,intrinsicRanks:2}));
