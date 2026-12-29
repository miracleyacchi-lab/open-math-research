import fs from "node:fs";
const c=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),p=c.prime;
if(p!==31)throw Error("field");
const mod=x=>(x%p+p)%p,inv=x=>{for(let a=1;a<p;a++)if(mod(a*x)===1)return a;throw Error("zero")};
const dot=(x,y)=>mod(x.reduce((s,v,i)=>s+v*y[i],0));
const cross=(x,y)=>[mod(x[1]*y[2]-x[2]*y[1]),mod(x[2]*y[0]-x[0]*y[2]),mod(x[0]*y[1]-x[1]*y[0])];
const mul=(D,x)=>D.map(v=>dot(v,x));
const add=(x,y)=>x.map((v,i)=>mod(v+y[i])),sub=(x,y)=>x.map((v,i)=>mod(v-y[i])),sc=(x,a)=>x.map(v=>mod(v*a));
function det(A){A=A.map(x=>x.slice());let d=1;for(let j=0;j<A.length;j++){let i=j;while(i<A.length&&!A[i][j])i++;if(i===A.length)return 0;if(i!==j){[A[i],A[j]]=[A[j],A[i]];d=mod(-d)}const z=A[j][j],q=inv(z);d=mod(d*z);for(let k=j+1;k<A.length;k++){const a=mod(A[k][j]*q);A[k]=A[k].map((v,l)=>mod(v-a*A[j][l]));}}return d;}
for(let D of c.D){
 const tr=mod(D[0][0]+D[1][1]+D[2][2]),b=mod(D[0][0]*D[1][1]-D[0][1]*D[1][0]+D[0][0]*D[2][2]-D[0][2]*D[2][0]+D[1][1]*D[2][2]-D[1][2]*D[2][1]),a=mod(-tr),e=mod(-det(D));
 const disc=mod(a*a*b*b-4*b*b*b-4*a*a*a*e-27*e*e+18*a*b*e);
 if(!disc||!mod(c.h**3+a*c.h**2+b*c.h+e))throw Error("D eigenvalues");
}
const X=c.D.map(D=>sub(sc(c.w0,c.h),mul(D,c.w0))),rows=[];
for(const f of c.frames){
 const v=f.vectors;
 if(!dot(v[0],cross(v[1],v[2]))||v[2][0]!==1)throw Error("v basis");
 const L=c.D.map(D=>v.map(x=>cross(x,mul(D,x))));
 if(L.some(l=>l.some(x=>!x.some(Boolean))))throw Error("plane zero");
 const W=L.map(l=>cross(l[0],l[1]));
 if(W.some(w=>!w.some(Boolean)))throw Error("pair normal");
 const pole=L.map((l,j)=>dot(W[j],l[2]));
 if(pole.some(Boolean))throw Error("not pole");
 const grad=c.D.map((D,j)=>[1,2].map(a=>{
   const e=[0,0,0];e[a]=1;
   return dot(W[j],add(cross(e,mul(D,v[2])),cross(v[2],mul(D,e))));
 }));
 const g=det(grad);if(!g||g!==f.gradientDet)throw Error("not transverse");
 const weights=c.D.map((D,j)=>{
   let A=dot(L[j][0],v[2]),B=dot(L[j][1],v[2]);
   if(!A&&!B){A=dot(L[j][0],mul(D,v[2]));B=dot(L[j][1],mul(D,v[2]));}
   if(!A&&!B)throw Error("rank0 local");
   return[mod(B*dot(L[j][0],X[j])),mod(-A*dot(L[j][1],X[j]))];
 });
 const z=det(weights);if(!z||z!==f.leftWeightDet)throw Error("left weights");
 const row=W[0].flatMap(x=>W[1].map(y=>mod(x*y)));
 if(row.some((x,i)=>x!==f.row[i]))throw Error("tensor mismatch");
 rows.push(row);
}
const d=det(rows);if(!d||d!==c.determinant||rows.length!==9)throw Error("rank9");
console.log(JSON.stringify({prime:p,frames:rows.length,rank:9,determinant:d,pass:true}));
