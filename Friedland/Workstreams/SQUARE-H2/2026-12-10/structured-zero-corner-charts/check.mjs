function replay(){
 const P=101,mod=x=>((x%P)+P)%P,R=n=>Array.from({length:n},(_,i)=>i);
 let state=20261210>>>0;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 const chk=(b,msg)=>{if(!b)throw Error(msg)};
 const mat=(r,c,fn)=>({r,c,a:R(r).map(i=>R(c).map(j=>mod(fn(i,j))))});
 const zero=(r,c)=>mat(r,c,()=>0), random=(r,c)=>mat(r,c,()=>rnd(P));
 const add=(A,B)=>{chk(A.r===B.r&&A.c===B.c,"add shape");return mat(A.r,A.c,(i,j)=>A.a[i][j]+B.a[i][j])};
 const sub=(A,B)=>{chk(A.r===B.r&&A.c===B.c,"sub shape");return mat(A.r,A.c,(i,j)=>A.a[i][j]-B.a[i][j])};
 const mul=(A,B)=>{chk(A.c===B.r,"mul shape");return mat(A.r,B.c,(i,j)=>A.a[i].reduce((s,x,k)=>s+x*B.a[k][j],0))};
 const eq=(A,B)=>A.r===B.r&&A.c===B.c&&A.a.every((r,i)=>r.every((v,j)=>v===B.a[i][j]));
 const id=n=>mat(n,n,(i,j)=>+(i===j));
 const tr=A=>mat(A.c,A.r,(i,j)=>A.a[j][i]);
 const hor=(A,B)=>{chk(A.r===B.r,"hor");return mat(A.r,A.c+B.c,(i,j)=>j<A.c?A.a[i][j]:B.a[i][j-A.c])};
 const ver=(A,B)=>{chk(A.c===B.c,"ver");return mat(A.r+B.r,A.c,(i,j)=>i<A.r?A.a[i][j]:B.a[i-A.r][j])};
 const block=(A,B,C,D)=>ver(hor(A,B),hor(C,D));
 const inv=x=>{for(let a=1;a<P;a++)if(mod(a*x)===1)return a;throw Error("inverse")};
 function reduce(A,n=A.c){const M=A.a.map(x=>x.slice());let r=0,piv=[];
  for(let j=0;j<n&&r<A.r;j++){let k=M.findIndex((a,i)=>i>=r&&a[j]!==0);if(k<0)continue;[M[r],M[k]]=[M[k],M[r]];let a=inv(M[r][j]);M[r]=M[r].map(x=>mod(x*a));for(let i=0;i<A.r;i++)if(i!==r){let b=M[i][j];if(b)M[i]=M[i].map((x,k)=>mod(x-b*M[r][k]))}piv.push(j);r++}return {rank:r,M,piv}}
 const rank=A=>reduce(A).rank;
 const inverse=A=>{chk(A.r===A.c,"square");const Q=reduce(hor(A,id(A.r)),A.c);chk(Q.rank===A.r,"invertible");return mat(A.r,A.c,(i,j)=>Q.M[i][A.c+j])};
 function full(r,c){for(let k=0;k<1000;k++){const A=random(r,c);if(rank(A)===Math.min(r,c))return A}throw Error("full");}
 const exact=(r,c,k)=>mul(full(r,k),full(k,c));
 const stats={prime:P,structuredCases:0,zeroCornerCases:0,selectedSchurCases:0,rankIdentities:0,reconstructionEntries:0,parameterCounts:0,emptyStripCases:0,emptyPivotCases:0,maxOrder:0};
 for(let n=0;n<=5;n++)for(let u=0;u<=5;u++)for(let x=0;x<=Math.min(n,u);x++)for(let y=0;y<=Math.min(n,u);y++)for(let z=0;z<=Math.min(u-x,u-y);z++){
  const B=full(n,x),C=full(y,n),L=random(u-y,y),RR=random(x,u-x),A=random(y,x),D=random(y,u-x),E=random(u-y,x),H=exact(u-y,u-x,z);
  const K=add(add(H,mul(L,D)),mul(sub(E,mul(L,A)),RR));
  chk(eq(sub(sub(K,mul(L,D)),mul(sub(E,mul(L,A)),RR)),H),"core recovery");stats.reconstructionEntries+=(u-y)*(u-x);
  const S=hor(B,mul(B,RR)),T=ver(C,mul(L,C)),Q=block(A,D,E,K);
  const M=block(zero(n,n),S,T,Q);
  chk(rank(S)===x&&rank(T)===y&&rank(H)===z,"strips");chk(rank(M)===x+y+z,"rank decomposition");stats.rankIdentities+=4;
  const costs=x*(n+u-x)+y*(n+u-y)+y*x+y*(u-x)+(u-y)*x+z*(2*u-x-y-z);
  const expected=x*(n+u-x)+y*(n+u-y)+u*(x+y)-x*y+z*(2*u-x-y-z);
  chk(costs===expected,"affine count");stats.parameterCounts++;
  stats.zeroCornerCases++;if(x===0||y===0)stats.emptyStripCases++;
  // Put a selected rank-c marked pivot in front, retaining an actual zero marked residual.
  for(let c=0;c<=2;c++){
   const k=n+c,A0=full(c,c),N=random(c,n+u),W=random(n+u,c),tail=add(M,mul(mul(W,inverse(A0)),N)),big=block(A0,N,W,tail);
   chk(rank(big)===c+x+y+z,"selected schur rank");stats.rankIdentities++;
   chk(eq(sub(tail,mul(mul(W,inverse(A0)),N)),M),"selected residual");
   stats.reconstructionEntries+=(n+u)*(n+u);stats.selectedSchurCases++;if(c===0)stats.emptyPivotCases++;
   stats.structuredCases++;stats.maxOrder=Math.max(stats.maxOrder,k+u);
  }
 }
 return stats;
}
console.log(JSON.stringify(replay(),null,2));
