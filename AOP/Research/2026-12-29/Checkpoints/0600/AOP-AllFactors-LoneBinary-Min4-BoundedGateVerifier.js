// Exact arithmetic replay with min3 actual square defects, no assumed expected where defective.
function tau(a,b,c,r){
 const M=a*b,L=a+b-2,N=M*c,S=L+c;if(r<0)throw Error("negative");
 if(c>=M-L)return r>=Math.min(c,M)?N:r*c+r*Math.min(L,M-r);
 if(a===3&&b===c){if(b%2===1&&r===(3*b-1)/2)return 3*b*b-1;if(b===4&&r===5)return 44;}
 return Math.min(N,r*S);
}
const failures=[],reports=[];
for(let b=4;b<=12;b++){
 const a=4,M=a*b,s=a+b-1,Mp=M-s;let counts={total:0,odd:0,direct:0,trunc:0,etaPos:0,lowDef:0};
 let minGap=999,maxEta=0;const ff=[];
 for(let c=b;c<=Mp;c++){
  const T=c+s,L=T-2,S=T-1,N=M*c,r=N%T;counts.total++;
  for(const p of new Set([Math.floor(2*N/T),Math.ceil(2*N/T)])){
   if(!(p%2)){if((p/2)*S>N)ff.push({a,b,c,p,why:"even rank"});continue;}
   const k=(p-1)/2,e=r-1,kap=T-r-1;if(e<=0||kap<=0){counts.direct++;continue;}counts.odd++;
   const b0=Math.min(e,kap),h=k+1,co=e+b0,d=co-2*b0+2,m=h-b0,g=k-c;
   const Np=(a-1)*(b-1)*(c-1),DL=Np-tau(a-1,b-1,c-1,k-1),DH=Np-tau(a-1,b-1,c-1,k-2),DT=Np-tau(a-1,b-1,c-1,k-3);
   if(k<a+b-2||k<b0||m<3||k*S>N){ff.push({a,b,c,p,k,e,kap,m,DL,DH,DT,why:"rank/count"});continue;}
   const tr=h*S>N;if(tr)counts.trunc++;if((tr&&e>kap)||(!tr&&kap>k)){ff.push({a,b,c,p,why:"radial count"});continue;}
   let B=DL-1;if(g<=a-3)B=Math.max(B,s-2*g-4+DL);if(g<=b-3)B=Math.max(B,b-g-3+DL);
   const gap=m+d-1-B;minGap=Math.min(minGap,gap);
   const eta=tr?Math.max(0,DT-3):Math.max(0,DH-(k-kap+2));maxEta=Math.max(maxEta,eta);if(eta)counts.etaPos++;if(DL)counts.lowDef++;
   if(m<=DL-1||gap<=0||co-eta<=2*b0-2)ff.push({a,b,c,p,k,e,kap,m,DL,DH,DT,eta,gap,why:m<=DL-1?"zero Q":gap<=0?"gcd":"pencil"});
  }
 }
 reports.push({a,b,...counts,minGap,maxEta,fail:ff});failures.push(...ff);
}
for(const r of reports)console.log(JSON.stringify(r));
if(failures.length!==1||failures[0].b!==4||failures[0].c!==4||failures[0].p!==11)throw Error("unexpected gap");
console.log("Single intended small modular case (2,4,4,4), rank11 lower");
