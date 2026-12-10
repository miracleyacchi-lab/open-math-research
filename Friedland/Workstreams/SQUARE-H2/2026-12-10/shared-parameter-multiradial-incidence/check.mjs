function replayShared(){
  let state=20261210>>>0;
  const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const need=(b,s)=>{if(!b)throw Error(s)};
  const stats={primes:[101,1009],groups:0,pairs:0,full:0,deficient:0,rankZero:0,yPivots:0,zPivots:0,sharedCoordinateChecks:0,seed:20261210};
  for(const p of stats.primes){
    const mod=x=>((x%p)+p)%p;
    const inv=x=>{need(mod(x)!==0,"zero inverse");let b=mod(x),n=p-2,a=1;while(n){if(n&1)a=mod(a*b);b=mod(b*b);n>>=1}return a};
    const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+mod(x*b[i]),0));
    function select(A,n){
      const M=A.map(r=>r.slice()),perm=range(A.length),cs=[];
      for(let j=0,k=0;j<n&&k<M.length;j++){let i=M.findIndex((r,l)=>l>=k&&r[j]!==0);if(i<0)continue;[M[k],M[i]]=[M[i],M[k]];[perm[k],perm[i]]=[perm[i],perm[k]];const a=inv(M[k][j]);for(let l=k+1;l<M.length;l++){const f=mod(M[l][j]*a);for(let s=j;s<n;s++)M[l][s]=mod(M[l][s]-f*M[k][s])}cs.push(j);k++}
      return {r:perm.slice(0,cs.length),c:cs};
    }
    const minor=(A,r,c)=>r.map(i=>c.map(j=>A[i][j]));
    function det(A){let M=A.map(r=>r.slice()),v=1;for(let k=0;k<M.length;k++){let i=M.findIndex((r,l)=>l>=k&&r[k]!==0);if(i<0)return 0;if(i!==k){[M[k],M[i]]=[M[i],M[k]];v=mod(-v)}let a=M[k][k];v=mod(v*a);a=inv(a);for(let i=k+1;i<M.length;i++){let f=mod(M[i][k]*a);for(let j=k;j<M.length;j++)M[i][j]=mod(M[i][j]-f*M[k][j])}}return v}
    function cramer(B,b){let D=det(B);need(D!==0,"singular pivot");return {D,N:range(B.length).map(j=>det(B.map((r,i)=>r.map((x,k)=>k===j?b[i]:x))))}}
    function kernelRecover(A,r,c,v){
      const free=v.map((x,j)=>c.includes(j)?0:x),B=minor(A,r,c),b=r.map(i=>mod(-dot(A[i],free))),{D,N}=cramer(B,b);
      const num=free.map(x=>mod(D*x));c.forEach((j,i)=>num[j]=N[i]);
      return {D,num};
    }
    for(let d=1;d<=5;d++)for(let trial=0;trial<24;trial++){
      const m=2*d+1,n=m,E=4,scale=range(m).map(()=>1+rand(p-1));
      const F=(l,a,b)=>b===a+l?scale[a]:0;
      const rows=y=>range(d).map(l=>range(n).map(b=>dot(range(m).map(a=>F(l,a,b)),y)));
      const recovered=[];
      for(let r0=0;r0<E;r0++){
        const mode=(trial+r0)%6;
        const y=range(m).map(i=>mode===0?0:mode===1?+(i===m-1):mode===2?+(i===m-2):mode===3?+(i===0):mode===4?+(i===Math.max(0,m-3)):rand(p));
        const R0=rows(y),pv=select(R0,n),j=pv.r.length;
        const z=range(n).map(a=>pv.c.includes(a)?0:rand(p));
        const zsol=cramer(minor(R0,pv.r,pv.c),pv.r.map(i=>mod(-dot(R0[i],z))));
        pv.c.forEach((a,i)=>z[a]=mod(zsol.N[i]*inv(zsol.D)));
        need(R0.every(row=>dot(row,z)===0),"z not kernel");
        let DY=1,NY=y.slice();
        if(j<d){
          stats.deficient++;if(j===0)stats.rankZero++;
          const k=range(d).find(k=>!pv.r.includes(k));
          const tr=minor(R0,pv.r,pv.c),T=range(j).map(b=>range(j).map(a=>tr[a][b]));
          const la=cramer(T,pv.c.map(b=>R0[k][b]));
          const lambda=la.N.map(x=>mod(x*inv(la.D)));
          need(range(n).every(b=>mod(R0[k][b]-dot(lambda,pv.r.map(i=>R0[i][b])))===0),"row relation");
          const M=range(n).map(b=>range(m).map(a=>mod(F(k,a,b)-dot(lambda,pv.r.map(i=>F(i,a,b))))));
          need(M.every(row=>dot(row,y)===0),"y not kernel");
          const Yp=select(M,m);need(Yp.r.length>=d,"minimum rank");
          const yy=kernelRecover(M,Yp.r.slice(0,d),Yp.c.slice(0,d),y);
          DY=yy.D;NY=yy.num;stats.yPivots+=d;
        }else stats.full++;
        const R1=rows(NY);
        need(R1.every((row,l)=>row.every((v,b)=>v===mod(DY*R0[l][b]))),"scaled rows");
        const zz=kernelRecover(R1,pv.r,pv.c,z);
        stats.zPivots+=j;
        const D=mod(DY*zz.D),N=[...NY.map(x=>mod(x*zz.D)),...zz.num.map(x=>mod(x*DY))];
        need(D!==0,"local denominator");const target=[...y,...z];
        need(N.every((v,i)=>v===mod(D*target[i])),"local numerator");
        recovered.push({D,N,target});stats.pairs++;
      }
      const D=recovered.reduce((a,v)=>mod(a*v.D),1);
      for(let r=0;r<E;r++){
        const other=recovered.reduce((a,v,i)=>i===r?a:mod(a*v.D),1);
        for(let i=0;i<m+n;i++){need(mod(recovered[r].N[i]*other*inv(D))===recovered[r].target[i],"shared chart recovery");stats.sharedCoordinateChecks++;}
      }
      stats.groups++;
    }
  }
  return stats;
}
console.log(JSON.stringify(replayShared(),null,2));
