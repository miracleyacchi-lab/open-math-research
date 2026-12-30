// Exact bounded integer gates, actual min3 core square law and elementary reduced min2.
function tau3(b,c,r){const M=3*b,L=b+1,N=M*c,S=L+c;if(c>=M-L)return r>=Math.min(c,M)?N:r*c+r*Math.min(L,M-r);if(b===c){if(b%2===1&&r===(3*b-1)/2)return N-1;if(b===4&&r===5)return 44;}return Math.min(N,r*S);}
function tau2(B,C,z){let M=2*B,L=B;return z>=Math.min(C,M)?M*C:z*C+z*Math.min(L,M-z);}
const special=new Set(["3,3,7","4,4,9","4,4,10","5,5,13","5,7,15"]);
const reports=[],fails=[];
for(let b=3;b<=11;b++){
 let counts={total:0,odd:0,direct:0,modular:0,squareDefective:0,trunc:0,etaPos:0},minGap=999,maxEta=0,ff=[];
 for(let c=b;c<2*b-2;c++){
  const N=3*b*c,s=b+2,T=c+s,L=T-2,S=T-1,r=N%T;counts.total++;
  for(const p of new Set([Math.floor(2*N/T),Math.ceil(2*N/T)])){
   if(special.has([b,c,p].join(","))){counts.modular++;continue;}
   if(!(p%2)){const k=p/2;if(tau3(b,c,k)!==k*S)ff.push({b,c,p,why:"even"});continue;}
   const k=(p-1)/2,e=r-1,kap=T-r-1;if(e<=0||kap<=0){counts.direct++;continue;}counts.odd++;
   const q=Math.min(e,kap),h=k+1,co=e+q,d=co-2*q+2,m=h-q,g=k-c;
   if(k<b+1||q>k||tau3(b,c,k)!==k*S){ff.push({b,c,p,k,e,kap,m,why:"count"});continue;}
   const lowDef=2*(b-1)*(c-1)-tau2(b-1,c-1,k-1); if(lowDef)ff.push({b,c,p,why:"lowdef"});
   let bad=1;if(g===0)bad=Math.max(bad,s-4);const gap=m+d-1-bad;minGap=Math.min(minGap,gap);if(gap<=0||m<2)ff.push({b,c,p,m,gap,why:"gcd"});
   const coreRank=tau3(b,c,h);let eta;
   if(c===b&&b%2&&h===(3*b-1)/2){counts.squareDefective++;if(coreRank!==N-1||e!==2||q>k-1||m<3)ff.push({b,c,p,why:"sqdef count"});const DD=2*(b-1)*(c-1)-tau2(b-1,c-1,k-3);eta=Math.max(0,DD-4);}
   else if(h*S>N){counts.trunc++;if(coreRank!==N||e>kap||m<3)ff.push({b,c,p,why:"tr count"});const DD=2*(b-1)*(c-1)-tau2(b-1,c-1,k-3);eta=Math.max(0,DD-3);}
   else {if(coreRank!==h*S||kap>k)ff.push({b,c,p,why:"ind count"});const DD=2*(b-1)*(c-1)-tau2(b-1,c-1,k-2);eta=Math.max(0,DD-(k-kap+2));}
   maxEta=Math.max(maxEta,eta);if(eta)counts.etaPos++;
   if(co-eta<=2*q-2)ff.push({b,c,p,co,q,eta,why:"pencil"});
  }
 }
 reports.push({b,...counts,minGap:minGap===999?null:minGap,maxEta,fail:ff});fails.push(...ff)
}
for(const r of reports)console.log(JSON.stringify(r));
if(fails.length)throw Error("arithmetic gate failure");
