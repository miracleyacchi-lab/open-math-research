function replay(){
 const P=7,mod=x=>((x%P)+P)%P,R=n=>Array.from({length:n},(_,i)=>i);
 let state=20261210>>>0;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 const check=(b,m)=>{if(!b)throw Error(m)};
 const inv=x=>{for(let i=1;i<P;i++)if(mod(x*i)===1)return i;throw Error("inverse")};
 function red(A,n){const M=A.map(r=>r.map(mod));let i=0,piv=[];for(let j=0;j<n&&i<M.length;j++){let k=M.findIndex((r,k)=>k>=i&&r[j]!==0);if(k<0)continue;[M[i],M[k]]=[M[k],M[i]];const a=inv(M[i][j]);M[i]=M[i].map(x=>mod(x*a));for(let k=0;k<M.length;k++)if(k!==i){const a=M[k][j];if(a)M[k]=M[k].map((v,j)=>mod(v-a*M[i][j]))}piv.push(j);i++}return {rank:i,M,piv}}
 const rank=(A,n)=>red(A,n).rank;
 const mv=(A,v)=>A.map(r=>mod(r.reduce((s,x,i)=>s+x*v[i],0)));
 const combination=(F,a)=>F[0].map((r,i)=>r.map((_,j)=>mod(F.reduce((s,A,k)=>s+a[k]*A[i][j],0))));
 const dirs=[[0,0,1],...R(P).map(a=>[0,1,a]),...R(P).flatMap(a=>R(P).map(b=>[1,a,b]))];
 function solve(A,v,k){const Q=red(A.map((r,i)=>[...r,v[i]]),k),x=Array(k).fill(0);Q.piv.forEach((j,i)=>x[j]=Q.M[i][k]);check(mv(A,x).every((a,i)=>a===v[i]),"dependence");return x}
 const stats={prime:P,groups:0,projectiveRankChecks:0,stepChecks:0,badSteps:0,ownDefects:0,otherOnlyDefects:0,diagonalRankChecks:0,kernelEntries:0,blockRankChecks:0,telescopeChecks:0,budgetChecks:0,minSlack:null};
 for(let g=2;g<=5;g++){const p=2*g+1,m=p+2;
  for(let trial=0;trial<24;trial++){let F;
   for(let a=0;a<500;a++){const C=R(3).map(()=>R(m).map(()=>R(m).map(()=>rnd(P))));if(rank(C[0],m)===m&&dirs.every(v=>rank(combination(C,v),m)>=p)){F=C;break}}
   check(F,"sample");stats.projectiveRankChecks+=dirs.length;
   for(let mode=0;mode<6;mode++){const y=R(g).map(()=>R(m).map(()=>rnd(P)));
    if(mode===1)y[0].fill(0);
    if(mode===2)y[1]=y[0].slice();
    if(mode===3)for(let i=0;i<g;i++)y[i]=y[0].map(x=>mod((i+1)*x));
    if(mode===4){const a=dirs.find(a=>rank(combination(F,a),m)<m);if(a){const Q=red(combination(F,a),m),j=R(m).find(j=>!Q.piv.includes(j)),v=Array(m).fill(0);v[j]=1;Q.piv.forEach((k,i)=>v[k]=mod(-Q.M[i][j]));y[0]=v}}
    // Deliberately place the next sender row in an earlier receiver's span.
    if(mode===5)y[1]=solve(F[0],mv(F[1],y[0]),m);
    const val=([i,l])=>mv(F[l],y[i]);let loss=0,coeffs=0,blocks=[];
    for(let t=0;t<g;t++){
     const C=R(g).map(i=>{const old=[...R(t).map(s=>[s,0]),...(i<t?[[i,1],[i,2]]:[])],nw=R(i===t?3:1).map(l=>[t,l]),rows=old.map(val),basis=[];let r=rank(rows,m);
      for(const a of nw){const w=val(a),k=rank([...rows,w],m);if(k>r){r=k;basis.push(a);rows.push(w)}}
      return {old,nw,basis,loss:nw.length-basis.length}});
     const d=C.reduce((s,x)=>s+x.loss,0);loss+=d;stats.stepChecks++;check(d<=g-1+C[t].loss,"step");
     if(!d)continue;stats.badSteps++;
     const own=C[t].loss>0;own?stats.ownDefects++:stats.otherOnlyDefects++;
     const c=C[own?t:C.findIndex(v=>v.loss>0)],k=c.nw.find(a=>!c.basis.some(b=>a[0]===b[0]&&a[1]===b[1])),refs=[...c.old,...c.basis],rows=refs.map(val),a=solve(R(m).map(i=>rows.map(r=>r[i])),val(k),refs.length);
     coeffs+=a.length;check(a.length+d<=p,"coefficient cost");
     const alpha=R(3).map(l=>+(l===k[1]));refs.forEach((r,j)=>{if(r[0]===t)alpha[r[1]]=mod(alpha[r[1]]-a[j])});check(alpha.some(x=>x)&&rank(combination(F,alpha),m)>=p,"diagonal");stats.diagonalRankChecks++;
     const M=R(m).map(i=>R(g*m).map(j=>{const s=Math.floor(j/m),b=j%m;return mod((s===t?F[k[1]][i][b]:0)-refs.reduce((v,r,l)=>v+(r[0]===s?a[l]*F[r[1]][i][b]:0),0))}));
     check(mv(M,y.flat()).every(x=>x===0),"kernel");stats.kernelEntries+=m;
     for(let s=t+1;s<g;s++)check(M.every(r=>r.slice(s*m,(s+1)*m).every(x=>x===0)),"above");
     blocks.push(...M)
    }
    const bad=blocks.length/m;check(rank(blocks,g*m)>=bad*p,"block rank");stats.blockRankChecks++;
    const z=R(g).map(i=>rank([...R(g).map(t=>val([t,0])),val([i,1]),val([i,2])],m));check(loss+z.reduce((a,b)=>a+b,0)===g*(g+2),"telescope");stats.telescopeChecks++;
    const privateCount=coeffs+g*m-bad*p+z.reduce((a,b)=>a+m-b,0);
    const slack=2*g*m-g*(g+2)-privateCount;check(slack>=0,"budget");stats.minSlack=stats.minSlack===null?slack:Math.min(stats.minSlack,slack);stats.budgetChecks++;stats.groups++
   }
  }
 }
 check(stats.otherOnlyDefects>0,"missing other-only branch");
 return stats
}
console.log(JSON.stringify(replay(),null,2));
