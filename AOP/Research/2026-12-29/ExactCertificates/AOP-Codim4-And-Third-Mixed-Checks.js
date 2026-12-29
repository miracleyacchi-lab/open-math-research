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


let coreN=13;
function dot(x,y){return qmod(x.reduce((a,b,i)=>a+b*y[i],0))}
function pc(v,diff=-1){
 const [A,B,C,T]=v, x=cub(v,diff);
 const M=[[3],[0,1,2,3],[0,3],[1,3],[2,3],[0,1,3]];
 for(let i=0;i<coreN-8;i++){
  let mon=M[i]; let z=diff<0||mon.includes(diff)?1:0;
  for(let j of mon)if(j!==diff)z*=v[j];
  x.push(qmod(z));
 }
 return x;
}
function residueH(B, C,L,ty,h) {
 let row=[];
 for(let f=0;f<2;f++) {
   let v=C[f],f0=[0,1,2].filter(j=>j!==ty)[0],f1=[0,1,2].filter(j=>j!==ty)[1];
   function diff(a,b){return pc(v,a).map((z,j)=>qmod(v[a]*z-v[b]*pc(v,b)[j]));}
   let modes=ty===3?[pc(v,3),diff(0,1),diff(0,2)]:[pc(v,ty),pc(v,3),diff(f0,f1)];
   let ns=ker([...B.map(x=>pc(x)),pc(v),...modes]);if(ns.length!==h)return 0;
   for(let x of ns)row.push(C.map((w,j)=>j===f?0:qmod(dot(x,pc(w))*invs[qmod(L[f]-L[j])])));
 }
 return rref(row).det;
}
function fiber(C,ty,ss=7){
 const oth=[0,1,2].filter(j=>j!==ty),U=[2,3,5,7,11,13,17,19],V=[13,11,19,23,5,3,7,29];
 return C.map((v,i)=>{
   let z=[...v];z[oth[0]]=U[i];z[oth[1]]=qmod(ss*invs[U[i]]);
   if(ty===3){z[1]=V[i];z[2]=qmod(ss*invs[U[i]]*invs[V[i]])}
   return z;
 });
}
function seedN(B,O,rem) {
 let ty=rem.flatMap((z,i)=>Array(z).fill(i)),t=ty.length,U=coreN+2*t,S=4+t;
 let vs=B.concat(rem.flatMap((z,i)=>O[i].slice(0,z)));
 for(let e=0;e<t;e++)for(let i=0;i<vs.length;i++)if(i!==e+B.length&&sc(vs[i],ty[e])===sc(vs[e+B.length],ty[e]))return null;
 function F(u,i,d=-1){
  let x=d>=4?Array(coreN).fill(0):pc(u,d);
  for(let e=0;e<t;e++) {
   const uval=+(i===e+B.length);
   if(d>=4)x.push(+(d===e+4),d===e+4?sc(u,ty[e]):0);
   else x.push(d===-1?uval:0,qmod(uval*sc(u,ty[e],d)));
  }
  return x;
 }
 let Pb=vs.map((v,i)=>F(v,i)),QB=ker(Pb);
 if(QB.length!==U-vs.length)return null;
 function normal(i){return ker(Array.from({length:S},(_,j)=>{let fd=F(vs[i],i,j);return QB.map(b=>dot(fd,b));}));}
 return {U,S,vs,q:QB.length,normal};
}
function selectedMinor(row,r){
 let t0=rref(row).pivs;
 if(t0.length!==r)return 0;
 let R=rref(t0.map(j=>row.map(x=>x[j]))).pivs;
 return rref(R.map(i=>t0.map(j=>row[i][j]))).det;
}
function mixedStart(B,O,rem){
 let v=seedN(B,O,rem);if(!v)return 0;
 const {q,vs,normal}=v,t=Math.floor(q/3),mod=q%3,zero=Array(q).fill(0);
 if(!mod||vs.length!==q)throw Error("not mixed");
 let row=[];
 for(let i=0;i<q;i++){
   let ns=normal(i);if(ns.length!==3)return 0;
   for(let x of ns)row.push(i<t?x.concat(zero,zero):i<2*t?zero.concat(x,zero):i<3*t?zero.concat(zero,x):mod===1?x.concat(x,x):i===3*t?x.concat(x,zero):zero.concat(x,x));
 }
 return rref(row).det;
}
function layer4Start(B,O,rem){
 let v=seedN(B,O,rem);if(!v)return 0;
 const {q,normal}=v,g=Math.ceil(q/4);
 let row=[];
 for(let i=0;i<g;i++){let ns=normal(i);if(ns.length!==4)return 0;row.push(...ns);}
 return selectedMinor(row,q);
}
function arr(n,f){return Array.from({length:n},(_,i)=>f(i))}
function cases(B,O,b,which){
 const n=O.length,out=[];
 for(let j=0;j<b**n;j++){
   const r=arr(n,k=>Math.floor(j/b**k)%b);
   if(which==="mix"&&(7+r.reduce((s,x)=>s+x,0))%3===0)continue;
   const d=(which==="mix"?mixedStart:layer4Start)(B,O,r);
   if(!d)return null;
   out.push(d);
 }
 return out;
}
function H(x){return require("node:crypto").createHash("sha256").update(JSON.stringify(x)).digest("hex")}

const B=[[620,5,393,921],[918,659,254,216],[283,27,657,600],[764,526,204,707],[281,672,932,472],[667,669,334,62],[749,20,89,458]];
const O=[[[73,721,608,389],[842,663,631,828],[528,523,680,391],[368,968,908,171],[861,389,701,534],[360,328,117,285],[566,768,890,329]],
[[935,35,91,112],[598,958,236,806],[972,530,856,400],[381,401,735,956],[763,328,757,630],[260,214,684,66],[522,8,457,296]],
[[828,526,209,798],[530,769,417,115],[231,701,122,601],[936,834,175,700],[435,594,177,290],[324,69,831,844],[310,904,449,870]],
[[507,64,86,87],[466,466,435,557],[854,58,705,432],[609,42,944,526],[1007,818,806,91],[456,931,800,873],[610,563,488,112]]];
const C=[[[389,2,508,772],[495,3,675,576],[957,5,405,163],[748,7,1,402],[676,11,551,546],[988,13,311,810],[650,17,772,568],[994,19,319,807]],
[[2,314,508,814],[3,64,675,518],[5,47,405,77],[7,529,1,385],[11,765,551,808],[13,148,311,871],[17,257,772,774],[19,952,319,671]],
[[2,508,464,605],[3,675,863,906],[5,405,443,748],[7,1,291,310],[11,551,811,823],[13,311,281,536],[17,772,687,212],[19,319,979,163]],
[[2,13,660,477],[3,11,520,849],[5,19,871,551],[7,23,351,432],[11,5,312,550],[13,3,440,810],[17,7,831,457],[19,29,11,993]]];
const L=[3,5,6,17,57,121,351,709];
function check(x,y,label){if(JSON.stringify(x)!==JSON.stringify(y))throw Error(label);}
for(let i=0;i<C.length;i++)check(fiber(C[i],i),C[i],"literal fiber coordinate mismatch");
coreN=14;
const mm=cases(B,O,6,"mix");if (!mm)throw Error("mixed start zero");
const mp=C.map((v,i)=>residueH(B,v.slice(0,6),L.slice(0,6),i,3));
check([mm.length,H(mm)],[864,"25b38be03a48795e2ca3ad742170206bd4af0e96275e9403e236002ef37f9f54"],"mixed whole replay");
check(mp,[515,639,345,677],"mixed pole");
coreN=13;
const hh=cases(B.slice(0,5),O,8,"four");if (!hh)throw Error("fourth start zero");
const hp=C.map((v,i)=>residueH(B.slice(0,5),v,L,i,4));
check([hh.length,H(hh)],[4096,"aa03276b2512e80d15c406ee6bc2c95f2e2cae9910eba900d46cfe3ca7dfa3da"],"fourth whole replay");
check(hp,[675,636,67,722],"fourth pole");
console.log(JSON.stringify({P,mixedStarts:[mm.length,H(mm)],fourthStarts:[hh.length,H(hh)],mixedPole:mp,fourthPole:hp}));
