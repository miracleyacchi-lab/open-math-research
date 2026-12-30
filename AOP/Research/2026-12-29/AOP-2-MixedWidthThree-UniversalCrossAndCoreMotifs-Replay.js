// GF1009 fixed universal width3 motifs, independent selected minor replay.
const P=1009,mod=x=>{let z=x%P;return z<0?z+P:z},cross=(a,b)=>[mod(a[1]*b[2]-a[2]*b[1]),mod(a[2]*b[0]-a[0]*b[2]),mod(a[0]*b[1]-a[1]*b[0])];
function inv(a){let x=P,y=mod(a),u=0,v=1;if(!y)throw Error("zero");while(y){let q=Math.floor(x/y);[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}if(x!==1)throw Error("not unit");return mod(u)}
function det(A){let d=1;for(let k=0;k<A.length;k++){let p=k;while(p<A.length&&!A[p][k])p++;if(p===A.length)return 0;if(p!==k){[A[p],A[k]]=[A[k],A[p]];d=mod(-d)}let pivot=A[k][k],ip=inv(pivot);d=d*pivot%P;for(let i=k+1;i<A.length;i++){let f=A[i][k]*ip%P;for(let j=k;j<A.length;j++)A[i][j]=mod(A[i][j]-f*A[k][j])}}return d}
function replay(rec){
 let entries=rec.kind==="cross"?Array.from({length:rec.m*3},(_,c)=>[c%3,Math.floor(c/3)]):rec.pairs;
 let yl=rec.y,yr=rec.kind==="cross"?rec.z:rec.y;
 let A=Array.from({length:rec.xs.length*3},(_,r)=>entries.map(([i,j])=>mod(rec.xs[Math.floor(r/3)][i]*rec.zs[Math.floor(r/3)][j]*cross(yl[i],yr[j])[r%3])));
 function chk(w){let z=det(w.pivotRows.map(i=>w.pivotCols.map(j=>A[i][j])));if(!z||z!==w.det)throw Error("minor");return z}
 return rec.kind==="cross"?{kind:"cross",m:rec.m,det:chk(rec)}:{kind:"core",p:rec.p,prefix:chk(rec.prefix),full:chk(rec.full)}
}
