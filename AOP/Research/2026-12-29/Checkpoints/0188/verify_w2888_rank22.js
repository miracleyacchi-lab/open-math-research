#!/usr/bin/env node
// Exact replay of a physical tensor-tangent minor, no random generators.
const fs=require('fs');
const W=JSON.parse(fs.readFileSync(process.argv[2]||'w2888_rank22_literal.json','utf8'));
const {format:dims,rankPoints:r,prime:p,ambient,affineColumns:D,selectedPhysicalRows:rows,actualIntegerPoints:points}=W;
const assert=(c,msg)=>{if(!c)throw Error(msg)};
assert(JSON.stringify(dims)==='[2,8,8,8]'&&r===22&&p===1009,'literal case');
for(let d=2;d*d<=p;d++)assert(p%d!==0,'prime');
const N=dims.reduce((a,b)=>a*b,1),ncols=r*(1+dims.reduce((a,d)=>a+d-1,0));
assert(N===ambient&&ncols===D&&D===506,'dimensions');
assert(points.length===r&&points.every(pt=>pt.length===dims.length&&pt.every((v,k)=>v.length===dims[k]&&v[0]===1&&v.every(a=>Number.isInteger(a)&&a>=0&&a<p))),'literal points');
assert(rows.length===D&&new Set(rows).size===D&&rows.every((v,i)=>Number.isInteger(v)&&0<=v&&v<N&&(i===0||rows[i-1]<v)),'selected physical row indices');
const coords=row=>{let ind=[];for(let k=dims.length-1;k>=0;k--){ind[k]=row%dims[k];row=Math.floor(row/dims[k]);}return ind;};
const A=rows.map(idx=>{
 const I=coords(idx),out=[];
 for(const pt of points){
  out.push(I.reduce((v,j,k)=>v*pt[k][j]%p,1)); // radial product
  for(let k=0;k<dims.length;k++)for(let j=1;j<dims[k];j++){
   // literal derivative with e_j in factor k, unchanged other factors
   out.push(I[k]===j?I.reduce((v,z,h)=>h===k?v:v*pt[h][z]%p,1):0);
  }
 }
 assert(out.length===D,'physical tangent columns');
 return Uint32Array.from(out);
});
const inv=Array.from({length:p},(_,a)=>{if(!a)return 0;let x=a,y=1,e=p-2;while(e){if(e&1)y=y*x%p;x=x*x%p;e>>=1;}return y;});
let det=1,swaps=0;
for(let c=0;c<D;c++){
 let j=c;while(j<D&&!A[j][c])j++;
 assert(j<D,'zero pivot '+c);
 if(j!==c){[A[c],A[j]]=[A[j],A[c]];det=p-det;swaps++;}
 let v=A[c][c];det=det*v%p;
 for(let i=c+1;i<D;i++){let w=A[i][c]*inv[v]%p;if(!w)continue;A[i][c]=0;
  for(let j=c+1;j<D;j++)A[i][j]=(A[i][j]+p*p-w*A[c][j])%p;
 }
}
assert(det===W.determinant&&det===424,'determinant mismatch');
console.log(JSON.stringify({status:'PASS',actualTensorDimensions:dims,fullPointCount:r,selectedOriginalMinor:[D,D],rank:D,modulus:p,determinant:det,rowSwaps:swaps}));
