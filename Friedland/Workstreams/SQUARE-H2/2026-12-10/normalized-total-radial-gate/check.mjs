function replayNormalization(){
 const need=(b,s)=>{if(!b)throw Error(s)};
 let state=20261210>>>0;
 const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 const range=n=>Array.from({length:n},(_,i)=>i);
 const stats={primes:[101,1009],matrices:0,rankChecks:0,transportEntries:0,basisDiagonalChecks:0,externalChecks:0,inverseEntries:0,zeroContractionTests:0,seed:20261210};
 for(const p of stats.primes){
  const mod=x=>((x%p)+p)%p;
  const inv=x=>{need(mod(x)!==0,"zero inverse");let b=mod(x),a=1,e=p-2;while(e){if(e&1)a=mod(a*b);b=mod(b*b);e>>=1}return a};
  const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+mod(x*b[i]),0));
  const transpose=A=>range(A[0].length).map(j=>A.map(r=>r[j]));
  const mul=(A,B)=>{const T=transpose(B);return A.map(a=>T.map(b=>dot(a,b)))};
  const mv=(A,v)=>A.map(a=>dot(a,v));
  const I=n=>range(n).map(i=>range(n).map(j=>+(i===j)));
  function reduce(A,extra){
   const m=A.length,n=A[0].length,M=A.map((r,i)=>extra?[...r,...extra[i]]:r.slice());let k=0;
   for(let j=0;j<n&&k<m;j++){let i=M.findIndex((r,l)=>l>=k&&r[j]!==0);if(i<0)continue;[M[k],M[i]]=[M[i],M[k]];let a=inv(M[k][j]);M[k]=M[k].map(v=>mod(v*a));for(let i=0;i<m;i++)if(i!==k){const f=M[i][j];M[i]=M[i].map((v,l)=>mod(v-f*M[k][l]))}k++}
   return {rank:k,rows:M};
  }
  function invertible(n){
   for(let trial=0;trial<1000;trial++){
    let A=range(n).map(()=>range(n).map(()=>rand(p))),B=reduce(A,I(n));if(B.rank!==n)continue;
    const Ai=B.rows.map(r=>r.slice(n));
    for(const P of [mul(A,Ai),mul(Ai,A)])for(let i=0;i<n;i++)for(let j=0;j<n;j++){need(P[i][j]===+(i===j),"inverse");stats.inverseEntries++}
    return [A,Ai];
   }
   throw Error("sampling");
  }
  for(let n=3;n<=12;n++)for(let t=0;t<20;t++){
   const [Y,Yi]=invertible(n),[Z,Zi]=invertible(n);
   const M=range(n).map(i=>range(n).map(j=>i===j?0:rand(p)));
   const cut=Math.floor(n/2),mode=t%4;
   if(mode<3)for(let i=0;i<n;i++)for(let j=0;j<n;j++)M[i][j]=mode===0?0:mode===1?(i<cut&&j>=cut?mod((i+1)*(j+1)):0):(i<cut&&j>=cut?mod((i+1)*(j+1)+i*i*j*j):0);
   const A=mul(mul(transpose(Yi),M),Zi),B=mul(mul(transpose(Y),A),Z);
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){need(B[i][j]===M[i][j],"matrix pullback");stats.transportEntries++}
   need(reduce(A).rank===reduce(M).rank,"rank invariance");stats.rankChecks++;
   if(mode===0){need(reduce(A).rank===0,"zero");stats.zeroContractionTests++}
   const ycols=transpose(Y),zcols=transpose(Z);
   for(let i=0;i<n;i++){need(dot(ycols[i],mv(A,zcols[i]))===M[i][i]&&M[i][i]===0,"own radial");stats.basisDiagonalChecks++}
   for(let j=0;j<8;j++){
    let y=range(n).map(()=>rand(p)),z=range(n).map(()=>rand(p));
    if(j%2===0){const row=mv(transpose(M),y),i=row.findIndex(x=>x!==0);if(i>=0){z[i]=0;z[i]=mod(-dot(row,z)*inv(row[i]))}need(dot(y,mv(M,z))===0,"normalized kernel")}
    const yy=mv(Y,y),zz=mv(Z,z);
    need(dot(yy,mv(A,zz))===dot(y,mv(M,z)),"bilinear pullback");
    need(mv(Yi,yy).every((x,i)=>x===y[i])&&mv(Zi,zz).every((x,i)=>x===z[i]),"inverse tuple");
    stats.externalChecks++;
   }
   stats.matrices++;
  }
 }
 return stats;
}
console.log(JSON.stringify(replayNormalization(),null,2));
