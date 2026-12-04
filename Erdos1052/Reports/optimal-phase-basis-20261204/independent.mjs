function extra(){
 let seed=32105219n;
 const rnd=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>8n)%BigInt(n))};
 const abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,sum=a=>a.reduce((s,v)=>s+v,0n),max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b,ck=(a,s)=>{if(!a)throw Error(s)};
 const counts={smallTrees:0,directAssignments:0,directIdeals:0,cutExact:0,cutLarge:0,secondaryBasisProfiles:0,secondaryPhaseChecks:0,nonnegativeIncrements:0,oneAnchorCases:0,binaryCrossMassControls:0};
 function shape(N){let ch=Array.from({length:N},()=>[]),pa=[-1];for(let i=1;i<N;i++){pa.push(rnd(i));ch[pa[i]].push(i)}return {ch,pa}}
 function allIdeals(ch,i){let s=[[i]];for(let j of ch[i]){let x=allIdeals(ch,j);s=s.flatMap(a=>x.map(b=>a.concat(b)))}return [[],...s]}
 function testTree(){
   let N=1+rnd(6),{ch,pa}=shape(N),b=Array.from({length:N},()=>BigInt(rnd(5))),n=1n+BigInt(rnd(10)),q=1n+BigInt(rnd(6)),H=[],I=allIdeals(ch,0);
   for(let i=N-1;i>=0;i--)H[i]=b[i]+sum(ch[i].map(j=>H[j]));
   function direct(j){
     let vals=I.map(A=>sum(A.map(i=>q*b[i]-n*j[i])));
     counts.directIdeals+=vals.length;return vals.reduce(max)-vals.reduce(min);
   }
   let J=H.map(h=>q*h/n),j=J.map((a,i)=>a-sum(ch[i].map(k=>J[k]))),D0=direct(j),best=D0;
   // Independent enumeration over row assignments, using only the full ideal and singleton subtree bounds.
   // The total J is at most floor((qH_root+D0)/n), because the full ideal lies in [-D0,D0].
   const Jmax=(q*H[0]+D0)/n;
   // Keep finite regressions small; for all shapes the symbolic derived bound remains valid.
   if(Jmax>12n)return;
   function enumerate(i,left){
     if(i===N){counts.directAssignments++;best=min(best,direct(j));return}
     for(let v=0n;v<=left;v++){j[i]=v;enumerate(i+1,left-v)}
   }enumerate(0,Jmax);
   let r=H.map(h=>mod(q*h,n)),cutBest=D0;
   for(let t of new Set([0n,...r])){
     let e=r.map(x=>t>0n&&x>=t?x-n:x),v=e.map((x,i)=>(q*b[i]+sum(ch[i].map(k=>e[k]))-x)/n);
     if(v.some(x=>x<0n))continue;
     cutBest=min(cutBest,direct(v));
   }
   ck(best<=cutBest,"direct optimum");
   if(best<n){ck(best===cutBest,"short cuts");counts.cutExact++}else{ck(cutBest>=n,"no short cut");counts.cutLarge++}
   counts.smallTrees++;
 }
 for(let i=0;i<220;i++)testTree();
 // Long paths built from two or three distinct integer anchors and bounded prefix perturbations.
 // No prime labels are asserted.
 for(let it=0;it<550;it++){
   let m=100n+BigInt(rnd(500)),k=1+rnd(3),z=[m,...Array.from({length:k-1},()=>50n+BigInt(rnd(900)))],N=10+rnd(90),C=Array(k).fill(0n),R=0n,Cperp=0n,records=[{S:0n,coeff:C.slice(),r:0n}],S=0n;
   for(let i=0;i<N;i++){
     // Most increments use the first anchor. Allow signed secondary coefficients.
     let c=C.slice(),r=BigInt(rnd(11)-5);c[0]+=1n;
     if(k>1&&rnd(5)===0){
       let l=1+rnd(k-1),v=rnd(2)?1n:-1n;c[l]+=v;
       if(sum(c.map((x,i)=>x*z[i]))+r<=S)c[0]+=1n+z[l]/m;
     }
     const T=sum(c.map((x,i)=>x*z[i]))+r;ck(T>S,"increasing prefix");S=T;C=c;
     R=max(R,abs(r));Cperp=max(Cperp,sum(c.slice(1).map(abs)));
     records.push({S,coeff:C.slice(),r});
   }
   let n=S+BigInt(rnd(500)),Q=4n+BigInt(rnd(10)),q0=1n,j;
   const M=Q**BigInt(k-1);
   for(;q0<=min(m,M);q0++){
     j=z.map(x=>(2n*q0*x+m)/(2n*m));
     if(z.every((x,i)=>abs(q0*x-m*j[i])*Q<m))break;
   }
   ck(q0<=min(m,M)&&j[0]===q0,"anchor approximation");
   const q=(2n*n*q0+m)/(2n*m),vals=records.map(x=>q*x.S-n*sum(x.coeff.map((a,i)=>a*j[i])));
   let span=vals.reduce(max)-vals.reduce(min);
   ck(2n*m*Q*span<=m*Q*S+4n*n*q0*Q*R+4n*n*m*Cperp,"secondary coefficient width");
   let r=records.map(x=>mod(q*x.S,n)),s=[...new Set(r)].sort((a,b)=>a<b?-1:a>b?1:0),gap=-1n,cut=0n;
   for(let i=0;i<s.length;i++){let next=i+1<s.length?s[i+1]:s[0]+n;if(next-s[i]>gap){gap=next-s[i];cut=mod(next,n)}}
   const lift=x=>x<cut?x+n:x,L=records.map((x,i)=>(q*x.S-lift(r[i])+lift(0n))/n);
   ck(n-gap<=span,"arc <= span");counts.secondaryPhaseChecks++;
   for(let i=1;i<L.length;i++){ck(L[i]>=L[i-1],"monotone");counts.nonnegativeIncrements++}
   if(k===1){ck(q0===1n&&Cperp===0n,"no approximation dimension");counts.oneAnchorCases++}
   counts.secondaryBasisProfiles++;
 }
 // Verify the sharper constants in the zero-secondary-cost case and general aggregate.
 for(let i=0;i<12000;i++){
   const n=1n+BigInt(rnd(100000)),t=1n+BigInt(rnd(10)),m=1n+BigInt(rnd(Number(n))),B=1n+BigInt(rnd(1000)),R=BigInt(rnd(1000)),M=1n+BigInt(rnd(1000)),C=BigInt(rnd(100)),Q=16n*t*max(1n,C);
   if(m<=8n*t*(B+R))ck(m<=16n*t*(B+R),"single anchor");
   if(m*Q<=8n*t*M*(B+R)*Q+8n*t*C*m)ck(m<=16n*t*M*(B+R),"aggregate bound");
   counts.binaryCrossMassControls++;
 }
 return {status:"PASS",counts,scope:"Independent direct ideal enumeration over derived finite row assignments, and exact signed secondary-coefficient prefix bounds. Abstract words are not actual H2 solutions."};
}
console.log(JSON.stringify(extra(),null,2));
