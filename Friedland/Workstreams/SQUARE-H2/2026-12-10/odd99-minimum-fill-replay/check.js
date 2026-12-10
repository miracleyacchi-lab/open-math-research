// Exact integer replay of the pinned source. Requires Node.js only.
function verify(src){
 const nums=name=>src.match(new RegExp("private def "+name+" : Array [^=]+:= #\\[([^\\]]+)\\]"))[1].match(/\d+/g).map(Number);
 const F=nums("factors"), S=nums("selected"), n=729,p=1009,d=810;
 const ok=(x,msg)=>{if(!x)throw Error(msg)};
 ok(F.length===810&&F.every(x=>x>=0&&x<1459),"factors");ok(S.length===n&&new Set(S).size===n&&S.every(x=>x>=0&&x<d),"selected");
 const mod=x=>((x%p)+p)%p;
 const M=S.map(c=>{const t=Math.floor(c/27), arm=Math.floor(c%27/9), q=c%9;
 return Int32Array.from({length:n},(_,j)=>{const i=Math.floor(j/81),y=Math.floor(j/9)%9,z=j%9;return mod(arm===0?(q===i?F[t*27+9+y]*F[t*27+18+z]:0):arm===1?(q===y?F[t*27+i]*F[t*27+18+z]:0):(q===z?F[t*27+i]*F[t*27+9+y]:0));});});
 const range=()=>Array.from({length:n},(_,i)=>i);
 const inv=x=>{let y=1;for(let k=p-2;k;k>>=1,x=x*x%p)if(k&1)y=y*x%p;return y};
 function eliminate(greedy){
 const A=M.map(r=>r.slice()),R=range(),C=range();let ops=0,det=1;
 for(let k=0;k<n;k++){
 let pi=k,pj=k;
 if(greedy){const rows=new Int32Array(n),cols=new Int32Array(n);
 for(let i=k;i<n;i++)for(let j=k;j<n;j++)if(A[i][j]){rows[i]++;cols[j]++;}
 let best=Infinity;
 for(let i=k;i<n;i++)for(let j=k;j<n;j++)if(A[i][j]){const s=(rows[i]-1)*(cols[j]-1);if(s<best){best=s;pi=i;pj=j;}}
 }
 if(pi!==k){[A[pi],A[k]]=[A[k],A[pi]];[R[pi],R[k]]=[R[k],R[pi]];det=-det;}
 if(pj!==k){for(const row of A){[row[pj],row[k]]=[row[k],row[pj]];}[C[pj],C[k]]=[C[k],C[pj]];det=-det;}
 const v=A[k][k];ok(v!==0,"zero pivot");det=mod(det*v);const iv=inv(v);
 for(let i=k+1;i<n;i++)if(A[i][k]){ops++;const z=A[i][k]*iv%p;for(let j=k;j<n;j++)A[i][j]=mod(A[i][j]-z*A[k][j]);}
 }
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)ok(A[i][j]===0,"lower");
 return {R,C,ops,det};
 }
 const old=eliminate(false),g=eliminate(true);ok(old.det===816&&g.det===816,"det mismatch");
 const B=g.R.map(i=>Int32Array.from(g.C,j=>M[i][j]));let count=0;
 for(let k=0;k<n;k++){const pivot=B[k][k];ok(pivot!==0,"fixed pivot");for(let i=k+1;i<n;i++){const z=B[i][k];if(z){count++;for(let j=0;j<n;j++)B[i][j]=mod(pivot*B[i][j]-z*B[k][j]);}}}
 for(let i=0;i<n;i++){ok(B[i][i]!==0,"diag");for(let j=0;j<i;j++)ok(B[i][j]===0,"fixed lower");}
 ok(count===g.ops,"ops");ok(old.ops===24869&&count===8047,"independent Python mismatch");
 const rowCodes=g.C,colCodes=g.R.map(i=>S[i]),inverse=Array(n);rowCodes.forEach((v,i)=>inverse[v]=i);
 ok(rowCodes.every((v,i)=>inverse[v]===i)&&inverse.every((v,i)=>rowCodes[v]===i),"inverse");
 return {dimension:n,det_mod_1009:old.det,old_row_updates:old.ops,new_row_updates:count,old_cell_updates:old.ops*n,new_cell_updates:count*n,permuted_row_codes:rowCodes,inverse_row_codes:inverse,permuted_column_codes:colCodes};
}
const fs=require('node:fs');
console.log(JSON.stringify(verify(fs.readFileSync(process.argv[2],'utf8')),null,2));
