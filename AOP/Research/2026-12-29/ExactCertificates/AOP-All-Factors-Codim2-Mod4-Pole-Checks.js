// Exact GF(251) conormal-checker exploration for codim2.
const P=1009; const qmod=x=>(x%P+P)%P;
const invs=Array(P).fill(0); for(let i=1;i<P;i++) for(let j=1;j<P;j++) if(i*j%P===1)invs[i]=j;
function rref(M) {let A=M.map(x=>x.map(qmod)),row=0,pivs=[],s=1;
 for(let j=0;j<A[0].length&&row<A.length;j++){
  let i=row;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;
  if(i!==row){[A[i],A[row]]=[A[row],A[i]];s=-s}
  const v=A[row][j]; s=qmod(s*v);const x=invs[v];
  for(let k=j;k<A[0].length;k++) A[row][k]=qmod(A[row][k]*x);
  for(let l=0;l<A.length;l++)if(l!==row) {
    const f=A[l][j];if(!f)continue;
    for(let k=j;k<A[0].length;k++)A[l][k]=qmod(A[l][k]-f*A[row][k]);
  }
  pivs.push(j); row++;
 }
 return {A,pivs,det:row===M.length&&row===M[0].length?s:0};
}
function ker(M){let {A,pivs}=rref(M),N=A[0].length;return Array.from({length:N},(_,i)=>i).filter(i=>!pivs.includes(i)).map(j=>{
 let v=Array(N).fill(0);v[j]=1;for(let i=0;i<pivs.length;i++)v[pivs[i]]=qmod(-A[i][j]);return v;
});}
function cub(v,diff=-1){
 let x=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++) {
 let V=1;for(let [j,u] of [a,b,c].entries()) V*=j===diff?u:(u?v[j]:1);x.push(qmod(diff===3?0:V));
 }
 return x;
}
function sc(v,ty,diff=-1){let val=1;for(let j=0;j<3;j++)if(j!==ty && j!==diff) val*=v[j];return (ty!==3&&ty===diff)||diff===3?0:qmod(val);}
function pc(v,diff=-1){const [A,B,C,T]=v;
 const x=cub(v,diff);
 if(diff===-1)return x.concat([T,qmod(T*A*B*C),qmod(T*B)]);
 if(diff===0)return x.concat([0,qmod(T*B*C),0]);
 if(diff===1)return x.concat([0,qmod(T*A*C),T]);
 if(diff===2)return x.concat([0,qmod(T*A*B),0]);
 if(diff===3)return x.concat([1,qmod(A*B*C),B]);
 throw "bad diff";
}
function dot(a,b) {return qmod(a.reduce((s,x,i)=>s+x*b[i],0))}
function residue(B,C,L,ty) {
 let row=[];
 for(let f=0;f<2;f++) {
   let v=C[f], f0=[0,1,2].filter(j=>j!==ty)[0], f1=[0,1,2].filter(j=>j!==ty)[1];
   function diff(a,b){return pc(v,a).map((z,j)=>qmod(v[a]*z-v[b]*pc(v,b)[j]));}
   const three = ty===3?[pc(v,3),diff(0,1),diff(0,2)] : [pc(v,ty),pc(v,3),diff(f0,f1)];
   const ns=ker([...B.map(x=>pc(x)),pc(v),...three]);
   if(ns.length!==2)return 0;
   for(let x of ns)row.push(C.map((w,j)=>j===f?0:qmod(dot(x,pc(w))*invs[qmod(L[f]-L[j])])))
 }
 return rref(row).det;
}
function baseStart(B,O,rem) {
 let ty=rem.flatMap((z,i)=>Array(z).fill(i)), t=ty.length,U=11+2*t,S=4+t, cq=6+t;
 let vs=B.concat(rem.flatMap((z,i)=>O[i].slice(0,z)));
 for(let e=0;e<t;e++)for(let i=0;i<vs.length;i++)if(i!==e+5 && sc(vs[i],ty[e])===sc(vs[e+5],ty[e]))return null;
 function F(u,i,d=-1){
  let x=d>=4?Array(11).fill(0):pc(u,d);
  for(let e=0;e<t;e++) {
   const uval=+(i===e+5);
   if(d>=4) x.push(+(d===e+4), d===e+4?sc(u,ty[e]):0);
   else x.push(d===-1?uval:0,qmod(uval*sc(u,ty[e],d)));
  }
  return x;
 }
 let Pb=vs.map((v,i)=>F(v,i));
 if(rref(Pb).pivs.length!==vs.length)return null;
 let qq=ker(Pb), row=[];
 for(let i=0;i<Math.ceil(cq/2);i++){
   let ns=ker([...Pb,...Array.from({length:S},(_,j)=>F(vs[i],i,j))]);
   if(ns.length!==2)return null;
   row.push(...ns);
 }
 const t0=rref(row).pivs;
 if(t0.length!==cq)return null;
 const m0=Array.from({length:row.length},(_,i)=>i);
 // Choose a square minor by pivot columns, then pivot rows in transposed restriction.
 const pi=t0.map(j=>row.map(x=>x[j]));
 const which=rref(pi).pivs;
 const det=rref(which.map(i=>t0.map(j=>row[i][j]))).det;
 return {det,q:cq,n:U,selrows:which,selcols:t0};
}


const B=[[154,1002,268,312],[879,53,520,871],[570,565,651,265],[481,170,691,788],[385,288,828,243]];
const O=[[[84,510,975,862],[196,487,261,735],[620,639,742,545]],
         [[422,577,926,969],[258,138,573,200],[233,206,243,505]],
         [[55,789,94,946],[323,715,660,501],[771,76,31,32]],
         [[672,435,607,339],[936,582,33,731],[1004,144,534,417]]];
const L=[3,5,6,17];
const C=[
 [[659,2,508,228],[799,3,675,561],[375,5,405,171],[605,7,1,488]],
 [[2,704,508,715],[3,364,675,244],[5,78,405,410],[7,629,1,288]],
 [[2,508,159,709],[3,675,190,110],[5,405,122,484],[7,1,420,875]],
 [[2,13,660,876],[3,11,520,431],[5,19,871,639],[7,23,351,647]]
];
const EXPECTED_SHA="79c2e25120538de9db8491c880dc4e7663af22a3f238843f62d08d95fa4801b0";
const start=Array.from({length:256},(_,code)=>{
 let rem=[code%4,Math.floor(code/4)%4,Math.floor(code/16)%4,Math.floor(code/64)];
 let v=baseStart(B,O,rem); if(!v||!v.det)throw Error("bad start "+code);
 return v.det;
});
const pole=C.map((v,ty)=>{
 if(v.some(x=>sc(x,ty)!==7))throw Error("not common literal fiber");
 const d=residue(B,v,L,ty);
 if(d!==[583,33,107,807][ty])throw Error("bad residue "+ty);
 return d;
});
const H=require("node:crypto").createHash("sha256").update(JSON.stringify(start)).digest("hex");
if(H!==EXPECTED_SHA)throw Error("start replay determinant digest mismatch");
console.log(JSON.stringify({P,startCount:start.length,startDeterminantsSHA:H,pole}));
