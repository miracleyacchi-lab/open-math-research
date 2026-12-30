// Exact bounded integer gates; actual reduced rank formulas from independently accepted min4/5 balanced + elementary unbalanced.
function tau(a,b,c,r){const M=a*b,L=a+b-2,N=M*c,S=L+c;if(r<0)throw Error("negative");if(c>=M-L)return r>=Math.min(c,M)?N:r*c+r*Math.min(L,M-r);return Math.min(N,r*S);}
const reports=[];
for(const [a,bstart,bend] of [[5,5,9],[6,6,8]])for(let b=bstart;b<=bend;b++){
 let counts={total:0,odd:0,direct:0,truncated:0,etaPositive:0,alphaBad:0,betaBad:0}, minGap=99999,maxEta=0,trunc=[];
 const M=a*b,s=a+b-1,Mp=M-s;
 for(let c=b;c<=Mp;c++){
  counts.total++;const T=c+s,L=T-2,S=T-1,N=M*c,r=N%T;
  for(const p of new Set([Math.floor(2*N/T),Math.ceil(2*N/T)])){
   if(!(p%2)){let k=p/2;if(k*S>N)throw Error("even core"); continue;}
   const k=(p-1)/2,e=r-1,kap=T-r-1;if(e<=0||kap<=0){counts.direct++;continue;}
   counts.odd++;const q=Math.min(e,kap),h=k+1,C0=e+q,d=C0-2*q+2,m=h-q,g=k-c;
   if(k<a+b-2||q>k||m<3||k*S>N)throw Error("counts");
   const tr=h*S>N;if(tr){counts.truncated++;if(e>kap)throw Error("wrong sign");}
   else if(kap>k)throw Error("kappa");
   const Np=(a-1)*(b-1)*(c-1),DL=Np-tau(a-1,b-1,c-1,k-1),DH=Np-tau(a-1,b-1,c-1,k-2),DT=Np-tau(a-1,b-1,c-1,k-3);
   if(DL)throw Error("DL");
   let B=-1;if(g<=a-3){B=Math.max(B,s-2*g-4);counts.alphaBad++;}if(g<=b-3){B=Math.max(B,b-g-3);counts.betaBad++;}
   const gap=m+d-1-B;minGap=Math.min(minGap,gap);if(gap<=0)throw Error("bad conormal");
   const eta=tr?Math.max(0,DT-3):Math.max(0,DH-(k-kap+2));maxEta=Math.max(maxEta,eta);if(eta){counts.etaPositive++;trunc.push({c,k,r,eta,co:C0,d});}
   if(C0-eta<=2*q-2)throw Error("eta");
  }
 }
 reports.push({a,b,...counts,minGap:minGap===99999?null:minGap,maxEta,trunc});
}
for(const r of reports)console.log(JSON.stringify(r));
