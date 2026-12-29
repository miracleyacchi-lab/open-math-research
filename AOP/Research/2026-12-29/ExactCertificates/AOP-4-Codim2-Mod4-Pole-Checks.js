// Exact GF(251) conormal-checker exploration for codim2.
const P=251; const qmod=x=>(x%P+P)%P;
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
function sc(v,ty,diff=-1){let val=1;for(let j=0;j<3;j++)if(j!==ty && j!==diff) val*=v[j];return ty===diff||diff===3?0:qmod(val);}
function pc(v,diff=-1){const [A,B,C,T]=v;
 const x=cub(v,diff);
 if(diff===-1)return x.concat([T,qmod(T*B*C),qmod(T*B)]);
 if(diff===0)return x.concat([0,0,0]);
 if(diff===1)return x.concat([0,qmod(T*C),T]);
 if(diff===2)return x.concat([0,qmod(T*B),0]);
 if(diff===3)return x.concat([1,qmod(B*C),B]);
 throw "bad diff";
}
function dot(a,b) {return qmod(a.reduce((s,x,i)=>s+x*b[i],0))}
function residue(B,C,L,ty) {
 let row=[];
 for(let f=0;f<2;f++) {
   let v=C[f], f0=[0,1,2].filter(j=>j!==ty)[0], f1=[0,1,2].filter(j=>j!==ty)[1];
   const D0=pc(v,f0),D1=pc(v,f1),ns=ker([...B.map(x=>pc(x)),pc(v),pc(v,ty),pc(v,3),D0.map((z,j)=>qmod(v[f0]*z-v[f1]*D1[j]))]);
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

const B=[[191,122,15,199],[104,145,87,15],[243,23,26,175],[140,38,174,120],[243,101,212,13]];
const O=[[[122,23,99,49],[187,38,189,218],[119,220,58,151]],
         [[202,18,163,202],[70,67,247,153],[76,71,90,107]],
         [[54,199,38,111],[52,88,131,222],[97,30,227,243]]];
const L=[3,5,6,17];
const cc=[
 [[63,2,129,32],[13,3,86,209],[27,5,152,118],[14,7,1,211]],
 [[2,100,129,155],[3,216,86,63],[5,24,152,238],[7,199,1,119]],
 [[2,129,246,203],[3,86,171,172],[5,152,195,145],[7,1,224,80]]
];
const expect=[177,182,97,202,155,49,248,224,206,203,170,161,133,243,104,7,153,68,37,9,175,171,223,175,54,169,239,106,142,48,1,117,98,139,209,243,61,59,193,75,211,240,224,179,68,245,45,7,172,226,173,92,140,206,98,21,222,81,207,224,13,173,91,172];
const checked=Array.from({length:64},(_,code)=>{
 const v=baseStart(B,O,[code%4,Math.floor(code/4)%4,Math.floor(code/16)]);
 if(!v||v.det!==expect[code])throw Error("bad start "+code);
 return v.det;
});
const poles=cc.map((v,i)=>{
 if(v.some(x=>sc(x,i)!==7))throw Error("not common literal fiber");
 const d=residue(B,v,L,i);
 if(d!==[105,63,167][i])throw Error("bad residue "+i);
 return d;
});
console.log(JSON.stringify({P,checked,poles}));
