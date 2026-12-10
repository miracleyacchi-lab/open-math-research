"use strict";
const fs=require("fs");
function produce(source){
const z=source.trim().split(/\s+/).map(Number),[a,m,t,P]=z,n=a*m*m,d=a+2*m,data=z.slice(6);if(data.length!==t*d||a!==9||m!==10||t!==34||P!==1009||data.some(x=>!Number.isInteger(x)||x<0||x>=2*n+1)||!(t*(d-2)>=n&&(t-1)*(d-2)<n))throw Error("shape/bounds/rank");
const mod=x=>(x%P+P)%P, rows=Array.from({length:t*d},()=>new Map()),cols=Array.from({length:n},()=>new Set());
for(let s=0;s<t;s++)for(let i=0;i<a;i++)for(let j=0;j<m;j++)for(let k=0;k<m;k++){const q=(i*m+j)*m+k,u=s*d;for(const [c,v] of [[u+i,data[u+a+j]*data[u+a+m+k]],[u+a+j,data[u+i]*data[u+a+m+k]],[u+a+m+k,data[u+i]*data[u+a+j]]])if(mod(v)){rows[c].set(q,mod(v));cols[q].add(c)}}
const orig=rows.map(x=>new Map(x));let rs=[],cs=[],updates=0,scalar=0,det=1;const inv=Array.from({length:P},(_,i)=>{if(!i)return 0;for(let j=1;j<P;j++)if(i*j%P===1)return j;throw Error("not prime")});
for(let k=0;k<n;k++){let best=Infinity,br=-1,bc=-1;outer:for(let i=0;i<rows.length;i++)if(rows[i].size){for(const j of rows[i].keys()){const cost=(rows[i].size-1)*(cols[j].size-1);if(cost<best){best=cost;br=i;bc=j;if(!cost)break outer}}}if(br<0)throw Error("rank "+k);rs.push(br);cs.push(bc);let pivot=rows[br].get(bc);det=mod(det*pivot);const ur=rows[br];for(const i of Array.from(cols[bc]))if(i!==br){let row=rows[i],z=mod(row.get(bc)*inv[pivot]);updates++;for(const [j,v] of ur){if(j===bc)continue;let w=mod((row.get(j)||0)-z*v);scalar++;if(w){row.set(j,w);cols[j].add(i)}else{row.delete(j);cols[j].delete(i)}}row.delete(bc);cols[bc].delete(i)}for(const j of ur.keys())cols[j].delete(br);ur.clear()}
 // Reconstruct the square minor independently directly from original integer factor products.
function entry(q,c){let k=q%m,j=Math.floor(q/m)%m,i=Math.floor(q/(m*m)),u=Math.floor(c/d)*d,l=c%d;if(l<a)return l===i?data[u+a+j]*data[u+a+m+k]:0;if(l<a+m)return l-a===j?data[u+i]*data[u+a+m+k]:0;return l-a-m===k?data[u+i]*data[u+a+j]:0}
const M=rs.map(i=>Int32Array.from(cs.map(j=>entry(j,i))));for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(mod(M[i][j])!==(orig[rs[i]].get(cs[j])||0))throw Error("entry mismatch");
let replay=0,diag=1,scale=1;for(let k=0;k<n;k++){const p=mod(M[k][k]);if(!p)throw Error("zero pivot "+k);diag=mod(diag*p);for(let i=k+1;i<n;i++){const q=mod(M[i][k]);if(q){replay++;scale=mod(scale*p);for(let j=0;j<n;j++)M[i][j]=mod(p*M[i][j]-q*M[k][j])}}}
for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(mod(M[i][j]))throw Error("lower");
if(det!==mod(diag*inv[scale])||new Set(rs).size!==n||new Set(cs).size!==n)throw Error("det mismatch");
const ci=Array(n);cs.forEach((v,i)=>ci[v]=i);for(let i=0;i<n;i++)if(cs[ci[i]]!==i||ci[cs[i]]!==i)throw Error("inverse");
return {data,rs,cs,ci,rank:n,shape:[n,t*d],det_permuted_mod:det,updates_rectangular:updates,replay,scalar,full_checker_updates:replay*n,diagonal_product:diag,scale_product:scale,lower_zero:n*(n-1)/2,grid:2*n+1,slack:t*(d-2)-n};
}
const o=produce(fs.readFileSync(process.argv[2],"utf8")); const lean=fs.readFileSync(process.argv[3],"utf8");
for(const [n,a] of Object.entries({factors:o.data,selected:o.rs,rowOrder:o.cs,rowInverse:o.ci})){const m=lean.match(new RegExp("private def "+n+" : Array [^=]+:= #\\[([\\s\\d,]+)\\]"));if(!m)throw Error("missing "+n);const v=m[1].split(",").map(x=>Number(x.trim()));if(v.length!==a.length||v.some((x,i)=>x!==a[i]))throw Error("array mismatch "+n)}
console.log(JSON.stringify(Object.fromEntries(Object.entries(o).filter(([k])=>!["data","rs","cs","ci"].includes(k))),null,2));
