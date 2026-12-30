
function mod(x,p){x%=p;return x<0?x+p:x}
function inv(a,p){let b=1,e=p-2;for(;e;e>>=1,a=a*a%p)if(e&1)b=b*a%p;return b}
function rng(seed,p){let x=seed>>>0;return n=>{x^=x<<13;x^=x>>>17;x^=x<<5;return n?((x>>>0)%n):1+(x>>>0)%(p-1)}}
function dot(a,b,p){let s=0;for(let i=0;i<a.length;i++)s+=a[i]*b[i];return mod(s,p)}
function nullspace(A,n,p){
 let B=A.map(r=>r.slice()); let m=B.length,piv=[],r=0;
 for(let j=0;j<n&&r<m;j++){let i=r;while(i<m&&!B[i][j])i++;if(i===m)continue;[B[i],B[r]]=[B[r],B[i]];
 let a=inv(B[r][j],p); for(let k=j;k<n;k++)B[r][k]=B[r][k]*a%p;
 for(let z=0;z<m;z++){if(z===r||!B[z][j])continue;let q=B[z][j];for(let k=j;k<n;k++)B[z][k]=mod(B[z][k]-q*B[r][k],p)}
 piv.push(j);r++}
 let ps=new Set(piv),ker=[];for(let j=0;j<n;j++)if(!ps.has(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<r;i++)v[piv[i]]=mod(-B[i][j],p);ker.push(v)}
 return {rank:r,ker,piv}
}
function rank(A,p){return nullspace(A,A[0]?.length||0,p).rank}
function product(v,p){let z=[1];for(let f of v){let a=[];for(let x of z)for(let y of f)a.push(x*y%p);z=a}return z}
function pure(dims,rand,p){let v=dims.map(d=>[1,...Array.from({length:d-1},()=>rand())]);let w=product(v,p),T=[w];for(let k=0;k<dims.length;k++)for(let j=1;j<dims[k];j++){let vv=v.slice();vv[k]=Array.from({length:dims[k]},(_,z)=>+(z===j));T.push(product(vv,p))}return {v,w,T}}
function transposeCols(C,M){return Array.from({length:M},(_,i)=>C.map(c=>c[i]))}


function echelonKernel(A,n,p,wantKer=true) {
  const m=A.length;let B=A.map(r=>Int32Array.from(r)), piv=[],r=0,det=1,sgn=1;
  for (let j=0;j<n&&r<m;j++){
    let z=r;while(z<m&&!B[z][j])z++;if(z===m)continue;
    if(z!==r){[B[z],B[r]]=[B[r],B[z]];sgn=-sgn}
    let a=B[r][j];det=det*a%p;let ai=inv(a,p),v=B[r];v[j]=1;
    for(let k=j+1;k<n;k++)v[k]=v[k]*ai%p;
    for(let i=r+1;i<m;i++){let w=B[i],c=w[j];if(!c)continue;w[j]=0;
      for(let k=j+1;k<n;k++){if(!v[k])continue;let u=(w[k]-c*v[k])%p;w[k]=u<0?u+p:u}}
    piv.push(j);r++;
  }
  let kernel=[];
  if(wantKer){let ps=new Set(piv);
    for(let free=0;free<n;free++)if(!ps.has(free)){let v=new Int32Array(n);v[free]=1;
      for(let i=r-1;i>=0;i--){let j=piv[i],s=0,w=B[i];for(let k=j+1;k<n;k++)if(v[k]&&w[k])s+=v[k]*w[k];v[j]=mod(-s,p)}
      kernel.push(v);
    }
  }
  return {rank:r,piv,ker:kernel,det:r===m&&m===n?mod(det*sgn,p):null};
}
function replayChain(raw,progress=false){
 let {P,Q,L,k,dims,p,a,b,E,comp,loR,loC,owners,lam,mu}=raw;
 let M=dims.reduce((a,b)=>a*b,1),C=dims.reduce((a,b)=>a+b-1,0)-1;
 let O=owners.map(v=>{let w=product(v,p),T=[w];for(let z=0;z<dims.length;z++)for(let h=1;h<dims[z];h++){let vv=v.slice();vv[z]=Array.from({length:dims[z]},(_,j)=>+(j===h));T.push(product(vv,p))}return{w,T}});
 let rowE=Array.from({length:a},()=>[]),colE=Array.from({length:b},()=>[]),idx=new Map();
 E.forEach(([i,j],z)=>{rowE[i].push(z);colE[j].push(z);idx.set(i*b+j,z)});
 let rmap=new Map(loR.map((v,i)=>[v,i])),cmap=new Map(loC.map((v,i)=>[v,i])),S=Array.from({length:L},()=>[]),sn=Array(L).fill(0),srcbyid=[],log=[];
 for(let id=0;id<E.length;id++){
  let [i,j]=E[id],cols=O[id].T.slice(),rr=[],cc=[],co=comp[id];
  for(let z of rowE[i])if(z!==id){rr.push([z,cols.length]);cols.push(O[z].w)}
  for(let z of colE[j])if(z!==id){cc.push([z,cols.length]);cols.push(O[z].w)}
  let Z=nullspace(transposeCols(cols,M),cols.length,p);
  if(Z.rank!==M||Z.ker.length!==C-Number(rmap.has(i))-Number(cmap.has(j)))return {bad:"local_source",i,j,rank:Z.rank,ker:Z.ker.length};
  let e={i,j,id,rr,cc,K:Z.ker,off:sn[co],co};S[co].push(e);srcbyid.push(e);sn[co]+=Z.ker.length;
 }
 function entries(e,axis,target,f,row){
  let vars=axis==="R"?lam:mu,list=axis==="R"?e.rr:e.cc;
  for(let z=0;z<e.K.length;z++){let s=0;for(let [id,j] of list)s+=mod(vars[id][target]-vars[e.id][target],p)*e.K[z][j]%p*dot(f,O[id].w,p);row[e.off+z]=mod(s,p)}
 }
 let ker=[],totH=0;
 for(let co=0;co<L;co++){let T=[];
  for(let j=co*k*P;j<(co+1)*k*P;j++)if(!cmap.has(j))for(let r=0;r<L;r++){
    let i=loR[r];if(idx.has(i*b+j))continue;let cols=[...colE[j],...rowE[i]].map(z=>O[z].w);let F=nullspace(cols,M,p);if(F.ker.length!==1)return {bad:"R_target",i,j,dim:F.ker.length};let row=new Int32Array(sn[co]);for(let id of colE[j])entries(srcbyid[id],"R",r,F.ker[0],row);T.push(row);
  }
  for(let i=co*k*Q;i<(co+1)*k*Q;i++)if(!rmap.has(i))for(let s=0;s<L;s++){
    let j=loC[s];if(idx.has(i*b+j))continue;let cols=[...rowE[i],...colE[j]].map(z=>O[z].w);let F=nullspace(cols,M,p);if(F.ker.length!==1)return {bad:"C_target",i,j,dim:F.ker.length};let row=new Int32Array(sn[co]);for(let id of rowE[i])entries(srcbyid[id],"C",s,F.ker[0],row);T.push(row);
  }
  let Z=echelonKernel(T,sn[co],p,true);log.push({co,source:sn[co],high:T.length,rank:Z.rank,residual:Z.ker.length,piv:Z.piv});
  if(Z.rank!==T.length)return {bad:"H_rank",co,rank:Z.rank,expected:T.length,log};ker.push(Z.ker);totH+=T.length;
  if(progress)notify({component:co,high:T.length,ker:Z.ker.length})
 }
 let off=[],n=0;for(let c=0;c<L;c++){off.push(n);n+=ker[c].length}
 let Zall=[];
 function project(row,co,out){for(let h=0;h<ker[co].length;h++){let s=0,v=ker[co][h];for(let j=0;j<row.length;j++)if(row[j])s+=row[j]*v[j];out[off[co]+h]=mod(s+out[off[co]+h],p)}}
 for(let r=0;r<L;r++)for(let s=0;s<L;s++){
  let i=loR[r],j=loC[s];if(idx.has(i*b+j))return {bad:"LL_owner"};
  let cols=[...rowE[i],...colE[j]].map(z=>O[z].w),F=nullspace(cols,M,p);if(F.ker.length!==2)return {bad:"LL_target",i,j,rank:F.rank};
  for(let f of F.ker){let row=new Int32Array(sn[r]),col=new Int32Array(sn[s]),out=new Int32Array(n);
    for(let id of rowE[i])entries(srcbyid[id],"C",s,f,row);for(let id of colE[j])entries(srcbyid[id],"R",r,f,col);
    project(row,r,out);project(col,s,out);Zall.push(out);
  }
 }
 let z=echelonKernel(Zall,n,p,false);return {highRank:totH,source:sn.reduce((a,b)=>a+b,0),llRows:Zall.length,llCols:n,llRank:z.rank,llPiv:z.piv,llDet:z.det,log};
}

function decodeChainLiteral(meta,chunks){
 if(chunks.length!==meta.chunks.length)throw new Error("chunk count");
 chunks.forEach((s,i)=>{if(s.length!==meta.chunks[i].length)throw new Error("chunk length "+i)});
 const s=chunks.join("");if(!/^[0-9a-z]+$/.test(s)||s.length!==meta.records*meta.recordWidth*2)throw new Error("literal size");
 let E=[],comp=[],owners=[],lam=[],mu=[];
 for(let z=0;z<meta.records;z++){
  let r=[];for(let j=0;j<meta.recordWidth;j++){let i=2*(z*meta.recordWidth+j);r.push(parseInt(s.slice(i,i+2),36))}
  comp.push(r[0]);E.push([r[1],r[2]]);owners.push([[1,r[3]],[1,r[4],r[5]],[1,r[6],r[7]]]);lam.push(r.slice(8,25));mu.push(r.slice(25,42));
 }
 return {P:meta.P,Q:meta.Q,L:meta.L,k:meta.k,dims:meta.dims,p:meta.p,seed:meta.seed,a:meta.a,b:meta.b,loR:meta.loR,loC:meta.loC,E,comp,owners,lam,mu};
}

// Use decodeChainLiteral(manifest, literalParts) then replayChain(raw,false); no random regeneration.
