// Root independent GF1009 replay, use: node this.js <repaired literal JSON>
const raw=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
function independentPacketReplay(raw){
 const p=raw.field,mod=x=>((x%p)+p)%p;
 const inv=x=>{let y=1,a=mod(x);if(!a)throw Error("zero");for(let n=p-2;n;n>>=1){if(n&1)y=mod(y*a);a=mod(a*a)}return y};
 function reduce(rows,n){const a=rows.map(v=>v.map(mod));let r=0;const piv=[];for(let c=n-1;c>=0&&r<a.length;c--){let j=a.findIndex((v,i)=>i>=r&&v[c]);if(j<0)continue;[a[r],a[j]]=[a[j],a[r]];let scale=inv(a[r][c]);a[r]=a[r].map(x=>mod(x*scale));for(let i=0;i<a.length;i++)if(i!==r){const q=a[i][c];if(q)a[i]=a[i].map((x,k)=>mod(x-q*a[r][k]))}piv.push(c);r++}const k=[];for(let c=0;c<n;c++)if(!piv.includes(c)){const x=Array(n).fill(0);x[c]=1;piv.forEach((j,i)=>x[j]=mod(-a[i][c]));k.push(x)}return {rank:r,k}}
 const prod=vs=>vs.reduce((u,v)=>u.flatMap(x=>v.map(y=>mod(x*y))),[1]);
 const point=v=>{if(v.some(x=>mod(x[0])===0))throw Error("chart");return {w:prod(v),t:[prod(v),...v.flatMap((f,i)=>f.slice(1).map((_,j)=>prod(v.map((g,k)=>k===i?g.map((_,l)=>+(l===j+1)):g))))]}};
 const inner=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0));
 const out=[];
 for(const s of raw.data){
  const A=s.kind==="packet"?s.Q:s.a,B=s.kind==="packet"?s.P:s.b,M=s.dims.reduce((a,b)=>a*b,1);
  const edges=s.kind==="packet"?Array.from({length:A*B},(_,i)=>[Math.floor(i/B),i%B]):s.G.E;
  const owners=s.raw.owners.map(point),R=Array.from({length:A},()=>[]),C=Array.from({length:B},()=>[]),map=new Map;
  edges.forEach(([a,b],i)=>{if(map.has(a*B+b))throw Error("duplicate");map.set(a*B+b,i);R[a].push(i);C[b].push(i)});
  const lr=s.kind==="packet"?[]:s.G.lowR,lc=s.kind==="packet"?[]:s.G.lowC;
  if(s.kind==="exception"){if(lr.length!==s.L||lc.length!==s.L||edges.some(([a,b])=>lr.includes(a)&&lc.includes(b)))throw Error("graph");if(R.some((v,i)=>v.length!==s.P-Number(lr.includes(i)))||C.some((v,i)=>v.length!==s.Q-Number(lc.includes(i))))throw Error("degree")}
  const src=[],tar=[];let init=0,ncols=0;
  for(let a=0;a<A;a++)for(let b=0;b<B;b++){
   const e=map.get(a*B+b),cols=e===undefined?[]:owners[e].t.slice(),idxA=[],idxB=[];
   for(const g of R[a])if(g!==e){idxA.push([g,cols.length]);cols.push(owners[g].w)}
   for(const g of C[b])if(g!==e){idxB.push([g,cols.length]);cols.push(owners[g].w)}
   const ri=reduce(Array.from({length:M},(_,i)=>cols.map(v=>v[i])),cols.length);
   if(ri.rank!==Math.min(M,cols.length))throw Error("local rank");
   init+=ri.rank;
   if(ri.k.length){if(e===undefined)throw Error("empty kernel");src.push({a,b,e,idxA,idxB,k:ri.k,off:ncols});ncols+=ri.k.length}
   if(ri.rank<M){if(s.kind==="packet")throw Error("packet coker");for(const f of reduce(cols,M).k)tar.push({a,b,r:lr.indexOf(a),c:lc.indexOf(b),f})}
  }
  if(s.kind==="packet"){
   for(let r=0;r<s.L;r++)for(let b=0;b<B;b++){let cols=C[b].map(i=>owners[i].w).concat(s.raw.lowRows[r].map(prod));let k=reduce(cols,M).k;if(k.length!==1)throw Error("low row");tar.push({a:-1,b,r,c:-1,f:k[0]})}
   for(let c=0;c<s.L;c++)for(let a=0;a<A;a++){let cols=R[a].map(i=>owners[i].w).concat(s.raw.lowCols[c].map(prod));let k=reduce(cols,M).k;if(k.length!==1)throw Error("low col");tar.push({a,b:-1,r:-1,c,f:k[0]})}
  }
  const mat=tar.map(t=>{const row=Array(ncols).fill(0);for(const x of src){if(t.r>=0&&x.b===t.b&&x.a!==t.a)x.k.forEach((v,i)=>row[x.off+i]=mod(x.idxA.reduce((acc,[g,j])=>acc+mod(s.raw.lam[g][t.r]-s.raw.lam[x.e][t.r])*v[j]*inner(t.f,owners[g].w),0)));if(t.c>=0&&x.a===t.a&&x.b!==t.b)x.k.forEach((v,i)=>row[x.off+i]=mod(x.idxB.reduce((acc,[g,j])=>acc+mod(s.raw.mu[g][t.c]-s.raw.mu[x.e][t.c])*v[j]*inner(t.f,owners[g].w),0)))}return row});
  const rank=reduce(mat,ncols).rank;
  if(rank!==Math.min(tar.length,ncols)||rank!==s.rank||ncols!==s.ncols||tar.length!==s.nrows||(s.kind==="exception"&&init!==s.init))throw Error(JSON.stringify({s:s.kind,rank,ncols,nrows:tar.length,init}));
  out.push({kind:s.kind,dims:s.dims,L:s.L,ncols,nrows:tar.length,rank,init})
 }
 return out
}
console.log(JSON.stringify(independentPacketReplay(raw),null,2));
