// Exact finite field GF1009. Pure AB paired/singleton marks; actual E_i normals and true last-factor Gale. No claimed universal rank.

const P=1009;
const norm=x=>{let q=x%P;return q<0?q+P:q};
const inv=x=>{x=norm(x);if(!x)throw Error("zero inv");let y=1,e=P-2;while(e){if(e&1)y=y*x%P;x=x*x%P;e>>=1}return y};
const dot=(a,b)=>norm(a[0]*b[0]+a[1]*b[1]+a[2]*b[2]);
const cross=(a,b)=>[norm(a[1]*b[2]-a[2]*b[1]),norm(a[2]*b[0]-a[0]*b[2]),norm(a[0]*b[1]-a[1]*b[0])];
const nonzero=a=>a.some(x=>x);
function rng(seed){let s=seed>>>0;return ()=>{s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)%P;}}
function rankMatrix(A,cols,record=false){
 let rows=A.length,k=0,pc=[],pr=[],ids=Array.from({length:rows},(_,i)=>i),det=1;
 for(let c=0;c<cols&&k<rows;c++){
  let z=k;while(z<rows&&!A[z][c])z++;if(z===rows)continue;
  if(z!==k){[A[k],A[z]]=[A[z],A[k]];[ids[k],ids[z]]=[ids[z],ids[k]]}
  let pivot=A[k][c],ip=inv(pivot),a=A[k];det=det*pivot%P;
  pc.push(c);pr.push(ids[k]);for(let j=c;j<cols;j++)a[j]=a[j]*ip%P;
  for(let i=k+1;i<rows;i++){let b=A[i],f=b[c];if(!f)continue;b[c]=0;for(let j=c+1;j<cols;j++){let q=(b[j]-f*a[j])%P;b[j]=q<0?q+P:q}}
  k++;
 }
 return {rank:k,pivotCols:record?pc:undefined,pivotRows:record?pr:undefined,det}
}
function build(B,C,r,seed){
 const v=2*B-r,d=v-1,N=B-v,h=r-C,Q=B+v,rand=rng(seed);
 let z=[],x=[],y=[],lines=[],owners=[];
 function point(){let a=[rand(),rand(),rand()];if(!nonzero(a))return point();return a}
 function fresh(a){return owners.every(b=>nonzero(cross(a,b)))}
 for(let s=0;s<v;s++){let a;do{a=point()}while(!fresh(a));z.push(a);owners.push(a)}
 for(let k=0;k<N;k++){
  let a,b,l;do{a=point()}while(!fresh(a)||lines.some(l=>!dot(l,a)));
  do{b=point();l=cross(a,b)}while(!fresh(b)||!nonzero(l)||lines.some(l=>!dot(l,b))||owners.some(c=>!dot(l,c)));
  x.push(a);y.push(b);lines.push(l);owners.push(a,b)
 }
 let D=Array.from({length:N},()=>Array.from({length:v},()=>rand()||1))
 let basis=z.map(zs=>{let p=zs.findIndex(t=>t);let others=[0,1,2].filter(j=>j!==p);return {p,others,ip:inv(zs[p])}})
 let ls=x.map((a,k)=>{let b=y[k],ij;for(let i=0;i<3&&!ij;i++)for(let j=i+1;j<3;j++)if(norm(a[i]*b[j]-a[j]*b[i])){ij=[i,j];break}
 let [i,j]=ij,den=norm(a[i]*b[j]-a[j]*b[i]),id=inv(den),l=[0,0,0];l[i]=norm(-a[j]*id);l[j]=norm(a[i]*id);return l});
 let normals=[],labels=[];
 function make(a,kind,i){
  let Ns=z.map(zs=>cross(a,zs)),coeff,params=[];
  if(kind==="sing"){for(let s=0;s<v;s++)if(s!==i){let u=new Int32Array(v);u[s]=1;params.push(u)}}
  else {coeff=Ns.map((ns,s)=>norm(D[i][s]*dot(ns,kind==="first"?y[i]:x[i])));let p=coeff.findIndex(a=>a);if(p<0)throw Error("degenerate owner");let ip=inv(coeff[p]);for(let s=0;s<v;s++)if(s!==p){let u=new Int32Array(v);u[s]=1;u[p]=norm(-coeff[s]*ip);params.push(u)}}
  let co=Array.from({length:N},(_,k)=>{
   if(kind!=="sing"&&k===i){
    if(kind==="first")return new Int32Array(v)
    let n=lines[k],p=n.findIndex(x=>x),ip=inv(n[p]);
    return Int32Array.from(Ns,(ns,s)=>norm(-D[k][s]*ns[p]*ip))
   }
   let q=dot(lines[k],a);if(!q)throw Error("unintended incidence");let scale=norm(dot(ls[k],a)*inv(q));return Int32Array.from(Ns,(ns,s)=>norm(scale*D[k][s]*dot(ns,y[k])))
  })
  let out=params.map(u=>{let arr=new Uint16Array(Q);for(let k=0;k<N;k++){let sum=0;for(let s=0;s<v;s++)if(u[s])sum+=u[s]*co[k][s];arr[k]=norm(sum)}
   for(let s=0;s<v;s++){let [i,j]=basis[s].others;arr[N+2*s]=norm(u[s]*Ns[s][i]);arr[N+2*s+1]=norm(u[s]*Ns[s][j])}return arr});
  normals.push(out);labels.push([kind,i]);
 }
 for(let k=0;k<N;k++){make(x[k],"first",k);make(y[k],"second",k)}
 for(let s=0;s<v;s++)make(z[s],"sing",s)
 let G=[];for(let i=0;i<r;i++)G.push(Array.from({length:h},()=>rand()));
 if(h>0){
  if(r<2*h)throw Error("r<2h");
  for(let st of [0,h]){let M=G.slice(st,st+h).map(a=>Uint16Array.from(a));if(rankMatrix(M,h).rank!==h)throw Error("G minors fail")}
 }
 let cols=r*d,rows=h*Q,transpose=cols<rows,small=Math.min(cols,rows),big=Math.max(cols,rows),A=Array.from({length:small},()=>new Uint16Array(big));
 for(let i=0;i<r;i++)for(let j=0;j<d;j++){
  let n=normals[i][j],c=i*d+j;for(let k=0;k<h;k++){let g=G[i][k];if(!g)continue;for(let a=0;a<Q;a++){let z=k*Q+a,val=g*n[a]%P;if(transpose)A[c][z]=val;else A[z][c]=val}}
 }
 return {raw:{B,C,r,v,d,N,h,Q,seed,x,y,z,D,G,transpose},A,rows:small,cols:big,expected:small}
}
function run(B,C,r,seed){
 let z=build(B,C,r,seed);let a=rankMatrix(z.A,z.cols,true);return {raw:z.raw,rank:a.rank,expected:z.expected,det:a.det,pivotRows:a.pivotRows,pivotCols:a.pivotCols}
}

// run(B,C,r,seed) returns actual inputs, rank, pivot rows/columns, determinant in selected row order.
