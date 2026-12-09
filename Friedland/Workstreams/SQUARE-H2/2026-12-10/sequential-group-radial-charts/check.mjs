// Executed deterministic exact modular regression.
function replay(){
 const mod=(x,p)=>((x%p)+p)%p;
 function inv(x,p){for(let i=1;i<p;i++)if(mod(x*i,p)===1)return i;throw Error("zero pivot")}
 function eq(a,b){if(a.length!==b.length||a.some((x,i)=>x!==b[i]))throw Error("mismatch")}
 function rr(A,n,p){let M=A.map(r=>r.slice()),piv=[],row=0;for(let j=0;j<n&&row<M.length;j++){let k=row;while(k<M.length&&!M[k][j])k++;if(k===M.length)continue;[M[row],M[k]]=[M[k],M[row]];let t=inv(M[row][j],p);M[row]=M[row].map(x=>mod(x*t,p));for(let k=0;k<M.length;k++)if(k!==row&&M[k][j]){let t=M[k][j];M[k]=M[k].map((x,i)=>mod(x-t*M[row][i],p))}piv.push(j);row++}return [M,piv]}
 const rank=(A,n,p)=>rr(A,n,p)[1].length;
 const dot=(a,b,p)=>mod(a.reduce((s,x,i)=>s+x*b[i],0),p);
 const tr=(A,n)=>Array.from({length:n},(_,j)=>A.map(r=>r[j]));
 function kernel(A,n,p){let [R,P]=rr(A,n,p),free=Array.from({length:n},(_,j)=>j).filter(j=>!P.includes(j));return free.map(j=>{let v=Array(n).fill(0);v[j]=1;P.forEach((k,i)=>v[k]=mod(-R[i][j],p));return v})}
 function basis(A,n,p){let B=[];for(let v of A)if(rank([...B,v],n,p)>B.length)B.push(v);return B}
 function reconstruct(A,y,p){let n=y.length,[R,P]=rr(A.map(r=>[...r,dot(r,y,p)]),n,p);let v=y.slice();P.forEach((j,i)=>{v[j]=mod(R[i][n]-R[i].slice(0,n).reduce((s,x,k)=>s+(P.includes(k)?0:x*y[k]),0),p)});eq(v,y);return P.length}
 let cases=0,own=0,other=0,clear=0,zchecks=0,defects=0;
 for(let p of [101,103])for(let d=2;d<=4;d++)for(let g=2;g<=6;g++){
 let m=2*g+2*d-3,n=m,low=m-d+1;
 let F=(l,y)=>Array.from({length:n},(_,k)=>k>=l?y[k-l]:0);
 let coord=(j)=>Array.from({length:m},(_,k)=>+(k===j));
 for(let mode=0;mode<8;mode++){
 let ys=Array.from({length:g},(_,i)=>mode===0?Array(m).fill(0):mode===1?coord(0):mode===2?coord(i%2):mode===3?coord(i):mode===4?coord(m-1):mode===5?(i%2?coord(0):Array(m).fill(0)):Array.from({length:m},(_,k)=>mod((i+1)**2*(k+3)**3+17*i*k+mode,p)));
 let H=Array.from({length:g},()=>[]),loss=0,charged=0;
 for(let j=0;j<g;j++){
 let y=ys[j],rows=Array.from({length:d},(_,l)=>F(l,y));
 let ds=d-(rank([...H[j],...rows],n,p)-H[j].length);
 let fail=Array.from({length:g},(_,i)=>i).filter(i=>i!==j&&rank([...H[i],rows[0]],n,p)===H[i].length);
 let missing=ds+fail.length;loss+=missing;defects+=missing;
 if(ds){
 let h=H[j].length,s=d-ds+1;
 let K=kernel(tr([...rows.slice(0,s),...H[j].map(v=>v.map(x=>mod(-x,p)))],n),s+h,p);
 if(!K.length)throw Error("no own witness");
 let w=K[0],k=w.slice(0,s).findIndex(x=>x!==0);if(k<0)throw Error("zero witness");w=w.map(x=>mod(x*inv(w[k],p),p));
 let alpha=[...w.slice(0,s),...Array(d-s).fill(0)];
 let M=Array.from({length:n},(_,q)=>Array.from({length:m},(_,v)=>alpha.reduce((a,x,l)=>a+(q===v+l?x:0),0)%p));
 let rhs=Array.from({length:n},(_,q)=>dot(w.slice(s),H[j].map(v=>v[q]),p));eq(M.map(r=>dot(r,y,p)),rhs);
 if(reconstruct(M,y,p)<low)throw Error("rank bound");
 let cost=low-h-(d-ds);if(cost<missing)throw Error("own budget");charged+=cost;own++;
 }else if(fail.length){
 let i=fail[0],h=H[i].length;let K=kernel(tr([rows[0],...H[i].map(v=>v.map(x=>mod(-x,p)))],n),1+h,p);
 if(!K.length||!K[0][0])throw Error("no other witness");
 let w=K[0].map(x=>mod(x*inv(K[0][0],p),p));eq(rows[0],Array.from({length:n},(_,q)=>dot(w.slice(1),H[i].map(v=>v[q]),p)));
 let M=Array.from({length:n},(_,q)=>Array.from({length:m},(_,v)=>+(q===v)));if(reconstruct(M,y,p)<low)throw Error("rank bound");let cost=low-h;if(cost<missing)throw Error("other budget");charged+=cost;other++;
 }else clear++;
 H=H.map((B,i)=>basis([...B,...(i===j?rows:[rows[0]])],n,p))
 }
 let ranks=H.reduce((s,B)=>s+B.length,0);if(ranks+loss!==g*(g+d-1)||charged+ranks<g*(g+d-1))throw Error("total budget");
 H.forEach(B=>{let K=kernel(B,n,p),z=K[0]||Array(n).fill(0);eq(B.map(v=>dot(v,z,p)),Array(B.length).fill(0));if(reconstruct(B,z,p)!==B.length)throw Error("z rank");zchecks++});cases++;
 }}
 return {cases,own,other,clear,zchecks,defects};
}
console.log(JSON.stringify(replay()));
