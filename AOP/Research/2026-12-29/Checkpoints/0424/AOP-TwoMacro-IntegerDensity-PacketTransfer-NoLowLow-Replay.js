#!/usr/bin/env node
// Replay from literal GF data. Usage node this.js AOP-TwoMacro-IntegerDensity-PacketTransfer-LiteralGF1009.json
// No random generation. Each W product and tangent reconstructed from supplied factor-coordinate arrays.
const raw=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
function mod(x,p){x%=p;return x<0?x+p:x}
function inv(a,p){let b=1,e=p-2;for(;e;e>>=1,a=a*a%p)if(e&1)b=b*a%p;return b}
function dot(a,b,p){let s=0;for(let i=0;i<a.length;i++)s+=a[i]*b[i];return mod(s,p)}
function product(v,p){let z=[1];for(let f of v){let a=[];for(let x of z)for(let y of f)a.push(x*y%p);z=a}return z}
function actual(v,p){let w=product(v,p),T=[w];for(let k=0;k<v.length;k++)for(let j=1;j<v[k].length;j++){let a=v.slice();a[k]=Array.from({length:v[k].length},(_,z)=>+(z===j));T.push(product(a,p))}return {w,T}}
function transpose(C,n){return Array.from({length:n},(_,i)=>C.map(c=>c[i]))}
function echelon(A,n,p){let B=A.map(r=>r.slice()),m=B.length,piv=[],r=0;
 for(let j=0;j<n&&r<m;j++){let i=r;while(i<m&&!B[i][j])i++;if(i===m)continue;[B[i],B[r]]=[B[r],B[i]];let a=inv(B[r][j],p);for(let k=j;k<n;k++)B[r][k]=B[r][k]*a%p;
 for(let z=0;z<m;z++)if(z!==r&&B[z][j]){let q=B[z][j];for(let k=j;k<n;k++)B[z][k]=mod(B[z][k]-q*B[r][k],p)}
 piv.push(j);r++}
 let ps=new Set(piv),ker=[];for(let j=0;j<n;j++)if(!ps.has(j)){let v=Array(n).fill(0);v[j]=1;for(let i=0;i<r;i++)v[piv[i]]=mod(-B[i][j],p);ker.push(v)}
 return {rank:r,ker,piv}
}
function test(s){
 let {P,Q,L,dims,field:p}=s,M=dims.reduce((a,b)=>a*b,1);
 if(p!==1009||s.field!==raw.field)throw Error("field");
 let O=s.raw.owners.map(v=>actual(v,p)),sources=[],targets=[],ncols=0,init=0;
 let a=s.kind==="packet"?Q:s.a,b=s.kind==="packet"?P:s.b;
 let E=s.kind==="packet"?Array.from({length:Q*P},(_,z)=>[Math.floor(z/P),z%P]):s.G.E;
 let lowR=s.kind==="packet"?[]:s.G.lowR,lowC=s.kind==="packet"?[]:s.G.lowC;
 if(E.length!==O.length)throw Error("owner count");
 let rowE=Array.from({length:a},()=>[]),colE=Array.from({length:b},()=>[]),ix=new Map();
 E.forEach(([i,j],z)=>{if(i<0||i>=a||j<0||j>=b||ix.has(i*b+j))throw Error("graph");ix.set(i*b+j,z);rowE[i].push(z);colE[j].push(z)});
 if(s.kind==="exception"){if(lowR.length!==L||lowC.length!==L||new Set(lowR).size!==L||new Set(lowC).size!==L)throw Error("low sets");
 if(E.some(([i,j])=>lowR.includes(i)&&lowC.includes(j)))throw Error("shared low pool collision");
 for(let i=0;i<a;i++)if(rowE[i].length!==P-Number(lowR.includes(i)))throw Error("row degree");
 for(let j=0;j<b;j++)if(colE[j].length!==Q-Number(lowC.includes(j)))throw Error("col degree");}
 for(let i=0;i<a;i++)for(let j=0;j<b;j++){
  let id=ix.get(i*b+j),cols=id===undefined?[]:O[id].T.slice(),rr=[],cc=[];
  for(let z of rowE[i])if(z!==id){rr.push([z,cols.length]);cols.push(O[z].w)}
  for(let z of colE[j])if(z!==id){cc.push([z,cols.length]);cols.push(O[z].w)}
  let z=echelon(transpose(cols,M),cols.length,p);
  if(z.rank!==Math.min(M,cols.length))throw Error("local rank");
  init+=z.rank;
  if(z.ker.length){if(id===undefined)throw Error("empty source");sources.push({i,j,id,rr,cc,K:z.ker,off:ncols});ncols+=z.ker.length}
  if(z.rank<M){if(s.kind==="packet")throw Error("packet inner coker");for(let f of echelon(cols,M,p).ker)targets.push({i,j,ir:lowR.indexOf(i),jc:lowC.indexOf(j),f})}
 }
 if(s.kind==="packet"){
  let RP=s.raw.lowRows.map(row=>row.map(v=>actual(v,p).w)),CP=s.raw.lowCols.map(row=>row.map(v=>actual(v,p).w));
  for(let r=0;r<L;r++)for(let j=0;j<P;j++){let Cc=[...colE[j].map(z=>O[z].w),...RP[r]];let z=echelon(Cc,M,p);if(z.ker.length!==1)throw Error("packet lowrow rank");targets.push({i:-1,j,ir:r,jc:-1,f:z.ker[0]})}
  for(let c=0;c<L;c++)for(let i=0;i<Q;i++){let Cc=[...rowE[i].map(z=>O[z].w),...CP[c]];let z=echelon(Cc,M,p);if(z.ker.length!==1)throw Error("packet lowcol rank");targets.push({i,j:-1,ir:-1,jc:c,f:z.ker[0]})}
 }
 let {lam,mu}=s.raw;
 let T=targets.map(t=>{let row=Array(ncols).fill(0);
  for(let e of sources){
   if(t.ir>=0&&t.j===e.j&&t.i!==e.i)for(let z=0;z<e.K.length;z++){
    let sum=0;for(let [id,j] of e.rr)sum+=mod(lam[id][t.ir]-lam[e.id][t.ir],p)*e.K[z][j]%p*dot(t.f,O[id].w,p);
    row[e.off+z]=mod(sum,p)}
   if(t.jc>=0&&t.i===e.i&&t.j!==e.j)for(let z=0;z<e.K.length;z++){
    let sum=0;for(let [id,j] of e.cc)sum+=mod(mu[id][t.jc]-mu[e.id][t.jc],p)*e.K[z][j]%p*dot(t.f,O[id].w,p);
    row[e.off+z]=mod(sum,p)}
  }return row});
 let rank=echelon(T,ncols,p);if(rank.rank!==Math.min(ncols,targets.length)||rank.rank!==s.rank||ncols!==s.ncols||targets.length!==s.nrows||rank.piv.join()!==s.piv.join()||(s.kind==="exception"&&init!==s.init))throw Error("transfer or replay mismatch");
 return {kind:s.kind,dims,P,Q,L,rows:targets.length,cols:ncols,rank:rank.rank,initialRank:init};
}
for(let item of raw.data)console.log(JSON.stringify(test(item)));
