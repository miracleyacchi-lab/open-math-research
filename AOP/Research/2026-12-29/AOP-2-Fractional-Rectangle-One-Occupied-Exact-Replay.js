// Exact independent reconstruction of five local rectangle actual tangent spans from raw JSON.
// node AOP-2-Fractional-Rectangle-One-Occupied-Exact-Replay.js AOP-2-Fractional-Rectangle-One-Occupied-Exact-Raw.json
'use strict';
const fs=require('fs'),raws=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
for(const raw of raws){
 const {P,a,u,v,rows,cols,owner,type}=raw,w=u+v;
 const m=x=>(x%P+P)%P,I=Array(P).fill(0);I[1]=1;
 for(let i=2;i<P;i++)I[i]=P-Math.floor(P/i)*I[P%i]%P;
 const e=(n,i)=>Array.from({length:n},(_,j)=>+(j===i));
 const T=(A,B,C)=>A.flatMap(i=>B.flatMap(j=>C.map(k=>i*j*k%P)));
 let cs=[];
 for(const z of rows)for(let q=0;q<w;q++)cs.push(T(z.A,z.B,e(w,q)));
 for(const z of cols)for(let p=0;p<w;p++)cs.push(T(z.A,e(w,p),z.C));
 if(owner)for(let i=0;i<a;i++)cs.push(T(e(a,i),owner.B,owner.C));
 let mat=Array.from({length:a*w*w},(_,i)=>cs.map(c=>c[i])),r=0,piv=[];
 for(let j=0;j<cs.length&&r<mat.length;j++){
  let p=r;while(p<mat.length&&!mat[p][j])p++;if(p===mat.length)continue;
  [mat[p],mat[r]]=[mat[r],mat[p]];
  let lead=mat[r][j],inv=I[lead];
  for(let k=r+1;k<mat.length;k++)if(mat[k][j]){let q=mat[k][j]*inv%P;for(let z=j;z<cs.length;z++)mat[k][z]=m(mat[k][z]-q*mat[r][z]);}
  piv.push(j);r++;
 }
 if(mat.length!==raw.actualRows||cs.length!==raw.actualCols||r!==raw.rank||JSON.stringify(piv)!==JSON.stringify(raw.pivots))throw Error('mismatch '+type);
 if(r!==a*w*w)throw Error('not full '+type);
 console.log(type+' '+mat.length+'x'+cs.length+' rank '+r+' exact PASS');
}
