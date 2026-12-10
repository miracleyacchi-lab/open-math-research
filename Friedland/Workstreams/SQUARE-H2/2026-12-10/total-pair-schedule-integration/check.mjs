function checkBudgets(){
 const cases={rankCounts:0,deficitChecks:0,boundaryChecks:0,minWithheldSlack:null,maxWidth:0};
 for(let a=8;a<=160;a++){
  const widths=[a,a+1,a+2,2*a-1,2*a,3*a,Math.max(a,a*(a-2)*(a-2)+1)];
  for(const m of new Set(widths)){
   const A=BigInt(a),M=BigInt(m),D=A+2n*M-2n,r=(A*M*M+D-1n)/D;
   if(r<3n*M||r>M*M)throw Error("critical count");
   cases.rankCounts++;cases.maxWidth=Math.max(cases.maxWidth,m);
   const ks=[0n,1n,M/2n,M-1n,M],bs=[0n,1n,M/2n,M];
   for(const k of new Set(ks))for(const B of new Set(bs)){
    const E=r-B-k,u=M-k,L=2n*M-2n;
    if(E<0n||k+E!==r-B||k+E<2n*M-1n)throw Error("withheld budget");
    const slack=k+E-(2n*M-1n);
    cases.minWithheldSlack=cases.minWithheldSlack===null?slack:Number(slack)<Number(cases.minWithheldSlack)?slack:cases.minWithheldSlack;
    for(const S0 of [0n,2n,L]){
     const need=2n*(M*M-r)+S0-k*L;
     const S1=need>0n?need:0n;
     for(const s of [S1,S1+1n,S1+2n]){
      const raw=2n*u*u+2n*k*u+S0-2n*E;
      const def=raw>0n?raw:0n;
      if(2n*(M*M-r)+S0>k*L+s||def>2n*B+s)throw Error("carry deficit");
      cases.deficitChecks++;
      if(k===0n||k===M||B===0n||B===M)cases.boundaryChecks++;
     }
    }
   }
  }
 }
 return {...cases,minWithheldSlack:String(cases.minWithheldSlack)};
}
console.log(JSON.stringify(checkBudgets(),null,2));
