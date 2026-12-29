#!/usr/bin/env node
// Replay exact selected original physical tensor-tangent minors. No random generation.
const fs=require('fs');
const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
for(const file of process.argv.slice(2)){
 const W=JSON.parse(fs.readFileSync(file,'utf8'));
 const {dims,W:small,n,b,prime:p,actualFullPoints:pts,actualAFiberLabels:fibs,selectedPhysicalRows:rows,selectedOriginalColsInPivotOrder:cols}=W;
 assert(p===1009,'prime fixed');for(let d=2;d*d<=p;d++)assert(p%d,'prime test');
 let N=dims.reduce((x,y)=>x*y,1),D=dims.reduce((x,y)=>x+y-1,1),C=pts.length*D+fibs.length*(n||0);
 assert(N===W.ambient&&C===W.affineColumns&&pts.length===W.full&&fibs.length===(W.alpha||0),'shape');
 const actual=(pt,ds)=>pt.length===ds.length&&pt.every((v,k)=>v.length===ds[k]&&v[0]===1&&v.every(a=>Number.isInteger(a)&&0<=a&&a<p));
 assert(pts.every(pt=>actual(pt,dims))&&fibs.every(pt=>actual(pt,[...small,b])),'literal factors');
 const R=rows.length;assert(R===cols.length&&R===Math.min(N,C)&&R===W.expectedRank,'minor shape');
 assert(rows.every((j,i)=>Number.isInteger(j)&&0<=j&&j<N&&(i===0||rows[i-1]<j)),'original row indices');
 assert(new Set(cols).size===R&&cols.every(j=>Number.isInteger(j)&&0<=j&&j<C),'original column indices');
 let desc=[];
 for(let pt of pts){desc.push([0,pt,-1,0]);for(let h=0;h<dims.length;h++)for(let j=1;j<dims[h];j++)desc.push([0,pt,h,j]);}
 for(let f of fibs)for(let a=0;a<n;a++)desc.push([1,f,small.length,a]);
 assert(desc.length===C,'physical columns');
 const coords=row=>{let I=[];for(let k=dims.length-1;k>=0;k--){I[k]=row%dims[k];row=Math.floor(row/dims[k]);}return I};
 let A=rows.map(row=>{let I=coords(row);return Uint32Array.from(cols.map(c=>{const [type,pt,h,j]=desc[c];if(h>=0&&I[h]!==j)return 0;let x=1;
  if(type===0){for(let i=0;i<dims.length;i++)if(i!==h)x=x*pt[i][I[i]]%p}
  else{for(let i=0;i<small.length;i++)x=x*pt[i][I[i]]%p;x=x*pt[small.length][I[small.length+1]]%p}
  return x;}))});
 const inv=Array(p).fill(0);for(let a=1;a<p;a++){let x=a,y=1,e=p-2;while(e){if(e&1)y=y*x%p;x=x*x%p;e>>=1}inv[a]=y}
 let det=1,swaps=0;
 for(let c=0;c<R;c++){let j=c;while(j<R&&!A[j][c])j++;assert(j<R,'zero pivot '+c);if(j!==c){[A[c],A[j]]=[A[j],A[c]];det=p-det;swaps++}let pv=A[c][c];det=det*pv%p;for(let i=c+1;i<R;i++){let f=A[i][c]*inv[pv]%p;if(!f)continue;A[i][c]=0;for(let k=c+1;k<R;k++)A[i][k]=(A[i][k]+p*p-f*A[c][k])%p;}}
 assert(det===W.pivotProductDeterminant&&det!==0,'determinant mismatch');
 console.log(JSON.stringify({status:'PASS',id:W.id,dims,ambient:N,columns:C,minor:R,det,prime:p,swaps}));
}
