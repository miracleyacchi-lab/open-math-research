function replay(){
 const result={primes:[101,1009],cases:0,emptyPivots:0,fullPivots:0,coordinates:0,selectedEquations:0,actualEquations:0,seed:20261210};
 let state=result.seed>>>0;
 const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 const need=(x,msg)=>{if(!x)throw Error(msg)};
 const range=n=>Array.from({length:n},(_,i)=>i);
 const perm=n=>{const a=range(n);for(let i=n-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
 for(const p of result.primes){
  const mod=x=>((x%p)+p)%p;
  const inv=x=>{need(mod(x)!==0,"inverse zero");let y=mod(x),v=1,e=p-2;while(e){if(e&1)v=mod(v*y);y=mod(y*y);e>>=1}return v};
  const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+mod(x*b[i]),0));
  function det(A){if(A.length===0)return 1;let d=0;for(let j=0;j<A.length;j++){if(A[0][j]===0)continue;d=mod(d+(j%2?-1:1)*A[0][j]*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))))}return d}
  function solve(A,b){const k=b.length,M=A.map((r,i)=>[...r,b[i]]);for(let j=0;j<k;j++){const z=M.findIndex((r,i)=>i>=j&&r[j]!==0);need(z>=0,"singular");[M[j],M[z]]=[M[z],M[j]];const a=inv(M[j][j]);M[j]=M[j].map(v=>mod(v*a));for(let i=0;i<k;i++)if(i!==j){const f=M[i][j];M[i]=M[i].map((v,l)=>mod(v-f*M[j][l]))}}return M.map(r=>r[k])}
  for(let n=1;n<=8;n++)for(let k=0;k<=Math.min(n,6);k++)for(let trial=0;trial<12;trial++){
   const m=k+2,cs=perm(n).slice(0,k),rs=perm(m).slice(0,k),free=range(n).filter(j=>!cs.includes(j));
   let B,d;do{B=range(k).map(()=>range(k).map(()=>rand(p)));d=det(B)}while(!d);
   const A=range(m).map(()=>range(n).map(()=>0));
   for(let i=0;i<k;i++)for(let j=0;j<n;j++)A[rs[i]][j]=cs.includes(j)?B[i][cs.indexOf(j)]:rand(p);
   for(let i=0;i<m;i++)if(!rs.includes(i)){const f=range(k).map(()=>rand(p));for(let j=0;j<n;j++)A[i][j]=dot(f,rs.map(r=>A[r][j]))}
   const v=range(n).map(j=>cs.includes(j)?0:rand(p));
   const rhs=rs.map(i=>mod(-dot(A[i],v)));
   const u=solve(B,rhs);cs.forEach((j,l)=>v[j]=u[l]);
   for(let i=0;i<m;i++){need(dot(A[i],v)===0,"actual kernel");result.actualEquations++}
   const w=v.map((x,j)=>cs.includes(j)?0:x);
   const rhs2=rs.map(i=>mod(-dot(A[i],w)));
   for(let i=0;i<k;i++){need(dot(B[i],cs.map(j=>v[j]))===rhs2[i],"actual pivot equation");result.selectedEquations++}
   for(let j=0;j<n;j++){
    const l=cs.indexOf(j);
    const num=l>=0?det(B.map((r,i)=>r.map((x,h)=>h===l?rhs2[i]:x))):mod(d*w[j]);
    need(num===mod(d*v[j]),"Cramer numerator");
    need(mod(num*inv(d))===v[j],"rational recovery");result.coordinates++;
   }
   result.cases++;if(k===0)result.emptyPivots++;if(k===n)result.fullPivots++;
  }
 }
 return result;
}
console.log(JSON.stringify(replay(),null,2));
