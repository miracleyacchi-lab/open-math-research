const P=1009,mod=x=>(x%P+P)%P;
function pow(a,k){let x=1;while(k){if(k&1)x=x*a%P;a=a*a%P;k>>=1}return x;}
function coords(d,j){return Array.from({length:d},(_,i)=>+(i===j))}
function kron3(x,y,z){return x.flatMap(a=>y.flatMap(b=>z.map(c=>a*b*c%P)))}
function trial(a,b,c,r){let s=17;function next(){s=s*48271%2147483647;return s%1009}
 let points=Array.from({length:r},()=>[a,b,c].map(d=>[1,...Array.from({length:d-1},next)]));
 let rows=points.flatMap(pt=>[kron3(...pt),...pt.flatMap((v,ax)=>Array.from({length:v.length-1},(_,j)=>kron3(...pt.map((v,i)=>i===ax?coords(v.length,j+1):v))))]);
 let orig=Array.from({length:rows.length},(_,i)=>i),rank=0,cols=[],piv=[],det=1;
 for(let j=0;j<rows[0].length&&rank<rows.length;j++){let i=rank;while(i<rows.length&&!rows[i][j])i++;if(i===rows.length)continue;
 [rows[i],rows[rank]]=[rows[rank],rows[i]];[orig[i],orig[rank]]=[orig[rank],orig[i]];
 let q=rows[rank][j];piv.push(q);cols.push(j);det=det*q%P;let inv=pow(q,P-2);for(let k=j;k<rows[rank].length;k++)rows[rank][k]=rows[rank][k]*inv%P;
 for(let i=rank+1;i<rows.length;i++){let u=rows[i][j];if(u)for(let k=j;k<rows[i].length;k++)rows[i][k]=mod(rows[i][k]-u*rows[rank][k])}rank++}
 return {dims:[a,b,c],r,rank,ambient:a*b*c,rowCount:rows.length,minorRows:orig.slice(0,rank),minorCols:cols,pivots:piv,det,points};
}
const C=[5,7,9].map(b=>trial(5,b,b+4,(5*b+3)/2));console.log(JSON.stringify(C));