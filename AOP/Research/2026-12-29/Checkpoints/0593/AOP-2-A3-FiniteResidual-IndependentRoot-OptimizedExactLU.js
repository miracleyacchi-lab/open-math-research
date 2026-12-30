// Independent literal replay of selected GF(1009) normal minors.
// Reconstruct every actual T_k by its three scalar row equations (cross x_k,a),
// then recover Q lambda coordinates. No generator rank code used.
const P=1009;
function mod(a){let z=a%P;return z<0?z+P:z}
function inverse(a){a=mod(a);if(!a)throw Error("zero inverse");let x=P,y=a,u=0,v=1;while(y){let q=Math.floor(x/y);[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}if(x!==1)throw Error("not unit");return mod(u)}
const dot=(a,b)=>mod(a[0]*b[0]+a[1]*b[1]+a[2]*b[2]);
const cr=(a,b)=>[mod(a[1]*b[2]-a[2]*b[1]),mod(a[2]*b[0]-a[0]*b[2]),mod(a[0]*b[1]-a[1]*b[0])];
const nz=a=>a.some(x=>x),sm=(a,s)=>a.map(x=>mod(x*s));
function ensure(ok,msg){if(!ok)throw Error(msg)}
const MUL=Array.from({length:P},(_,a)=>{const v=new Uint16Array(P);for(let b=0;b<P;b++)v[b]=a*b%P;return v});
function detSquare(A){
 let n=A.length,ans=1;
 for(let k=0;k<n;k++){let p=k;while(p<n&&!A[p][k])p++;if(p===n)return 0;if(p!==k){[A[p],A[k]]=[A[k],A[p]];ans=ans?P-ans:0;}const b=A[k],pivot=b[k],pi=inverse(pivot);ans=MUL[ans][pivot];for(let i=k+1;i<n;i++){const a=A[i],f=MUL[a[k]][pi];if(!f)continue;a[k]=0;const tab=MUL[f];for(let j=k+1;j<n;j++){let x=a[j]-tab[b[j]];a[j]=x<0?x+P:x;}}}return ans;}
function replay(rec){
 const {B,C,r,v,d,N,h,Q,x,y,z,D,G,transpose}=rec.raw;
 ensure(v===2*B-r&&d===v-1&&N===B-v&&h===r-C&&Q===B+v,"dimensions");
 ensure(x.length===N&&y.length===N&&z.length===v&&D.length===N&&G.length===r,"lengths");
 const labels=[];for(let i=0;i<N;i++)labels.push([0,i,x[i]],[1,i,y[i]]);for(let s=0;s<v;s++)labels.push([2,s,z[s]]);
 for(let i=0;i<r;i++){ensure(nz(labels[i][2]),"zero owner");for(let j=0;j<i;j++)ensure(nz(cr(labels[i][2],labels[j][2])),"proportional owner");}
 const n=x.map((a,k)=>cr(a,y[k]));
 for(let k=0;k<N;k++)for(let [type,i,a] of labels)if(type===2||i!==k)ensure(dot(n[k],a)!==0,"unintended pair incidence");
 const ell=x.map((a,k)=>{let b=y[k];for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){let u=mod(a[i]*b[j]-a[j]*b[i]);if(u){let l=[0,0,0];l[i]=mod(-a[j]*inverse(u));l[j]=mod(a[i]*inverse(u));ensure(dot(l,a)===0&&dot(l,b)===1,"dual pair");return l}}throw Error("pair");});
 const E=[];
 for(let [type,i,a] of labels){
  const ns=z.map(b=>cr(a,b));
  let ac=[],pivot=-1;
  if(type!==2){ac=ns.map((b,s)=>mod(D[i][s]*dot(b,type===0?y[i]:x[i])));pivot=ac.findIndex(t=>t);ensure(pivot>=0,"zero own hyperplane")}
  const cols=[];
  for(let s0=0;s0<v;s0++){
   if(type===2?s0===i:s0===pivot)continue;
   const p=new Array(v).fill(0);p[s0]=1;
   if(type!==2){p[pivot]=mod(-ac[s0]*inverse(ac[pivot]));ensure(mod(ac.reduce((s,a,j)=>s+a*p[j],0))===0,"normal parameter")}
   const U=ns.map((b,s)=>sm(b,p[s])),Tk=[],coord=new Uint16Array(Q);
   for(let s=0;s<v;s++){ensure(dot(U[s],a)===0&&dot(U[s],z[s])===0,"singleton tangent");const j0=z[s].findIndex(t=>t);let oth=[0,1,2].filter(j=>j!==j0);coord[N+2*s]=U[s][oth[0]];coord[N+2*s+1]=U[s][oth[1]]}
   for(let k=0;k<N;k++){
    let rhs=mod(-U.reduce((ss,u,s)=>ss+D[k][s]*dot(u,y[k]),0)),T;
    if(type!==2&&k===i){
     if(type===0)T=[0,0,0];
     else T=[0,1,2].map(j=>mod(-U.reduce((ss,u,s)=>ss+D[k][s]*u[j],0)));
    }else{
     let b=cr(x[k],a),bval=dot(b,y[k]);T=sm(b,mod(rhs*inverse(bval)));
    }
    ensure(dot(T,x[k])===0&&dot(T,y[k])===rhs&&dot(T,a)===0,"ordinary tangent row");
    const nn=n[k],j0=nn.findIndex(t=>t),lambda=mod((T[j0]-ell[k][j0]*rhs)*inverse(nn[j0]));
    for(let j=0;j<3;j++)ensure(T[j]===mod(lambda*nn[j]+ell[k][j]*rhs),"Q decomposition");
    coord[k]=lambda;Tk.push(T)
   }
   if(type===2)ensure(!nz(U[i]),"singleton A arm");
   if(type===0)ensure(!nz(Tk[i]),"first A arm");
   if(type===1)for(let j=0;j<3;j++)ensure(mod(Tk[i][j]+U.reduce((ss,u,s)=>ss+D[i][s]*u[j],0))===0,"second A arm");
   cols.push(coord);
  }
  ensure(cols.length===d,"actual normal dim");E.push(cols);
 }
 // Last-axis quotient columns nonzero: two disjoint h-row minors of G.
 ensure(r>=2*h,"G rows");for(let st of [0,h])ensure(detSquare(G.slice(st,st+h).map(a=>Uint16Array.from(a)))!==0,"G minor");
 const rows=h*Q,cols=r*d,Nminor=Math.min(rows,cols);
 ensure(transpose===(cols<rows)&&rec.rank===Nminor&&rec.expected===Nminor,"rank target");
 ensure(rec.pivotRows.length===Nminor&&rec.pivotCols.length===Nminor,"minor dimensions");
 ensure(new Set(rec.pivotRows).size===Nminor&&new Set(rec.pivotCols).size===Nminor,"pivot distinct");
 ensure(rec.pivotRows.every(i=>Number.isInteger(i)&&i>=0&&i<Math.min(rows,cols))&&rec.pivotCols.every(i=>Number.isInteger(i)&&i>=0&&i<Math.max(rows,cols)),"pivot bounds");
 const M=rec.pivotRows.map(rr=>Uint16Array.from(rec.pivotCols,cc=>{
   let row=transpose?cc:rr,col=transpose?rr:cc,al=Math.floor(row/Q),k=row%Q,i=Math.floor(col/d),j=col%d;
   return G[i][al]*E[i][j][k]%P;
 }));
 const d0=detSquare(M);ensure(d0!==0&&d0===rec.det,"det mismatch "+d0+" vs "+rec.det);
 return {B,C,r,rank:Nminor,det:d0};
}
