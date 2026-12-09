function check() {
  let state=20261210, trials=0, counts={}, equations=0, pivots=0;
  function random(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
  function require(b){if(!b)throw Error("regression failed");}
  for(const p of [101,1009]){
    const mod=x=>((x%p)+p)%p;
    const inv=x=>{x=mod(x);require(x!==0);let a=1,e=p-2;while(e){if(e&1)a=mod(a*x);x=mod(x*x);e>>=1;}return a;};
    const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+mod(x*b[i]),0));
    const transpose=(a,n)=>Array.from({length:n},(_,i)=>a.map(r=>r[i]));
    const range=n=>Array.from({length:n},(_,i)=>i);
    const shuffle=n=>{const a=range(n);for(let i=n-1;i>0;i--){let j=random(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;};
    function pivotCols(a,n){a=a.map(r=>r.slice());let row=0,out=[];for(let k=0;k<n&&row<a.length;k++){let l=a.findIndex((r,i)=>i>=row&&r[k]!==0);if(l<0)continue;[a[l],a[row]]=[a[row],a[l]];let v=inv(a[row][k]);for(let i=row+1;i<a.length;i++){let f=mod(a[i][k]*v);for(let j=k;j<n;j++)a[i][j]=mod(a[i][j]-f*a[row][j]);}out.push(k);row++;}return out;}
    function det(a){if(!a.length)return 1;let s=0;for(let j=0;j<a.length;j++){if(a[0][j]===0)continue;let d=det(a.slice(1).map(r=>r.filter((_,k)=>k!==j)));s=mod(s+(j%2?-1:1)*a[0][j]*d);}return s;}
    function solve(a,b){if(!a.length)return [];const d=det(a);require(d!==0);pivots++;return range(a.length).map(j=>mod(det(a.map((r,i)=>r.map((v,k)=>k===j?b[i]:v)))*inv(d)));}
    function recover(A,I,K,v){const free=range(v.length).filter(i=>!K.includes(i));const mat=I.map(i=>K.map(j=>A[i][j]));const rhs=I.map(i=>mod(-free.reduce((s,j)=>s+mod(A[i][j]*v[j]),0)));const x=solve(mat,rhs);const out=v.slice();K.forEach((k,i)=>out[k]=x[i]);require(out.every((x,i)=>x===v[i]));return out;}
    for(let d=1;d<=6;d++)for(let j=0;j<=d;j++)for(let trial=0;trial<15;trial++){
      const m=2*d-1+random(4),n=d+random(4),ym=shuffle(m),zn=shuffle(n),ls=shuffle(d);
      const roots=shuffle(p-1).slice(0,j).map(x=>x+1),weights=roots.map(()=>1+random(p-1));
      let seq=roots.map(()=>1);const y0=range(m).map(i=>{if(i>=2*d-1)return random(p);let w=dot(weights,seq);seq=seq.map((s,k)=>mod(s*roots[k]));return w;});
      let poly=[1];for(const t of roots){let q=Array(poly.length+1).fill(0);poly.forEach((v,k)=>{q[k]=mod(q[k]-t*v);q[k+1]=mod(q[k+1]+v);});poly=q;}
      const z0=range(n).map(i=>i>=d?random(p):(j===d?0:(poly[i]||0)));
      const y=ym.map(i=>y0[i]),z=zn.map(t=>z0[t]);
      const F=ls.map(l=>range(m).map(i=>range(n).map(t=>+(zn[t]<d&&ym[i]===l+zn[t]))));
      const R=F.map(f=>transpose(f,n).map(col=>dot(col,y)));
      require(R.every(r=>dot(r,z)===0));equations+=d;
      const J=pivotCols(transpose(R,n),d);require(J.length===j);
      const Z=pivotCols(J.map(i=>R[i]),n);require(Z.length===j);
      if(j<d){
        const k=range(d).find(i=>!J.includes(i));
        const lams=solve(Z.map(t=>J.map(i=>R[i][t])),Z.map(t=>R[k][t]));
        const M=range(n).map(t=>range(m).map(i=>mod(F[k][i][t]-J.reduce((s,l,u)=>s+mod(lams[u]*F[l][i][t]),0))));
        require(M.every(r=>dot(r,y)===0));
        const Y=pivotCols(M,m).slice(0,d);require(Y.length===d);
        const I=pivotCols(transpose(M.map(r=>Y.map(i=>r[i])),d),n);require(I.length===d);
        recover(M,I,Y,y);
        require(j+(m-d)+(n-j)===m+n-d);
      }else require(m+n-j===m+n-d);
      recover(R,J,Z,z);
      trials++;counts[`${p}/${d}/${j}`]=(counts[`${p}/${d}/${j}`]||0)+1;
    }
  }
  return {trials,rank_strata:Object.keys(counts).length,equations,nonempty_cramer_systems:pivots,seed:20261210,primes:[101,1009]};
}
console.log(JSON.stringify(check()));
