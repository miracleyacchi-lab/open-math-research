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

let coretype=3; // 0 for type-A distinguished, 3 for type-D distinguished
function pc(v,diff=-1){
 const [A,B,C,T]=v, x=cub(v,diff);
 let ss=sc(v,coretype,diff);
 const extra=coretype===0?2:0;
 const vv=diff===-1?[T,qmod(T*ss),qmod(T*B),qmod(T*v[extra])]:
  diff===3?[1,sc(v,coretype),B,v[extra]]:
  [0,qmod(T*ss),diff===1?T:0,diff===extra?T:0];
 return x.concat(vv);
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

function seedN(B,O,rem) {
 let ty=rem.flatMap((z,i)=>Array(z).fill(i)),t=ty.length,U=12+2*t,S=4+t;
 let vs=B.concat(rem.flatMap((z,i)=>O[i].slice(0,z)));
 for(let e=0;e<t;e++)for(let i=0;i<vs.length;i++)if(i!==e+B.length&&sc(vs[i],ty[e])===sc(vs[e+B.length],ty[e]))return null;
 function F(u,i,d=-1){
  let x=d>=4?Array(12).fill(0):pc(u,d);
  for(let e=0;e<t;e++) {
   const uval=+(i===e+B.length);
   if(d>=4)x.push(+(d===e+4),d===e+4?sc(u,ty[e]):0);
   else x.push(d===-1?uval:0,qmod(uval*sc(u,ty[e],d)));
  }
  return x;
 }
 let Pb=vs.map((v,i)=>F(v,i));
 if(rref(Pb).pivs.length!==vs.length)return null;
 return {U,S,vs,Pb,F};
}
function selectedMinor(row,r){
 let t0=rref(row).pivs;
 if(t0.length!==r)return 0;
 let R=rref(t0.map(j=>row.map(x=>x[j]))).pivs;
 return rref(R.map(i=>t0.map(j=>row[i][j]))).det;
}
function mixedStart(B,O,rem){
 let v=seedN(B,O,rem);if(!v)return 0;
 const {U,S,vs,Pb,F}=v,q=U-Pb.length,t=(q-1)/2,zero=Array(U).fill(0);
 if(q%2!==1||vs.length!==q)throw Error("not odd mixed");
 let row=[];
 for(let i=0;i<q;i++){
   let ns=ker([...Pb,...Array.from({length:S},(_,j)=>F(vs[i],i,j))]);if(ns.length!==2)return 0;
   for(let x of ns) row.push(i<t?x.concat(zero):i<2*t?zero.concat(x):x.concat(x));
 }
 return selectedMinor(row,2*q);
}
function layer3Start(B,O,rem){
 let v=seedN(B,O,rem);if(!v)return 0;
 const {U,S,vs,Pb,F}=v,q=U-Pb.length,g=Math.ceil(q/3);
 let row=[];
 for(let i=0;i<g;i++){
   let ns=ker([...Pb,...Array.from({length:S},(_,j)=>F(vs[i],i,j))]);if(ns.length!==3)return 0;
   row.push(...ns);
 }
 return selectedMinor(row,q);
}
function fiber(C,ty,ss=7){
 const oth=[0,1,2].filter(j=>j!==ty);
 const U=[2,3,5,7,11,13],V=[13,11,19,23,5,3];
 return C.map((v,i)=>{
   let z=[...v];z[oth[0]]=U[i];z[oth[1]]=qmod(ss*invs[U[i]]);
   if(ty===3){z[1]=V[i];z[2]=qmod(ss*invs[U[i]]*invs[V[i]])}
   if(sc(z,ty)!==ss)throw Error("bad fiber");
   return z;
 });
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
function arr(n,f){return Array.from({length:n},(_,i)=>f(i))}
function cases(B,O,b,which){
 const n=O.length,out=[];
 for(let j=0;j<b**n;j++){
   const r=arr(n,k=>Math.floor(j/b**k)%b);
   if(which==="mix"&&r.reduce((s,x)=>s+x,0)%2===0)continue;
   const d=(which==="mix"?mixedStart:layer3Start)(B,O,r);
   if(!d)return null;
   out.push(d);
 }
 return out;
}

const DATA=[
{ty:0,B:[[218,847,805,860],[545,850,217,886],[931,214,966,943],[179,501,474,92],[698,610,578,425],[909,381,118,588]],
 O:[[[915,362,669,362],[293,323,142,256],[333,543,635,948],[882,995,54,865],[257,613,139,360]],[[414,817,175,877],[352,607,685,755],[1001,918,916,693],[520,930,223,79],[64,299,765,317]],[[168,887,143,741],[962,745,1004,484],[302,877,748,2],[483,552,180,236],[121,160,283,16]]],
 C:[[[418,2,508,955],[206,3,675,30],[974,5,405,950],[638,7,1,892],[852,11,551,450],[703,13,311,698]],[[2,776,508,901],[3,261,675,149],[5,599,405,901],[7,364,1,126],[11,291,551,660],[13,996,311,237]],[[2,508,624,978],[3,675,865,358],[5,405,771,838],[7,1,214,524],[11,551,803,306],[13,311,336,337]]],
 mh:[32,"54c0685b409adce74915fbcabadf9a0735af35ddeb6d2bc881828f56bc6b4663"],
 hh:[216,"7bf09370d6bc956e4834990884e66dd854a02f3309b73267d9d81fd9b6119272"],
 mp:[894,605,127],hp:[481,934,316]},
{ty:3,B:[[994,826,155,824],[341,590,574,83],[495,387,505,824],[1008,176,372,823],[720,133,526,208],[188,214,320,549]],
 O:[[[347,12,242,921],[280,406,897,927],[142,925,847,222],[727,802,848,13],[726,279,199,393]],[[706,761,976,461],[569,520,583,144],[339,825,839,283],[100,174,332,929],[856,329,282,759]],[[919,8,321,378],[942,847,113,409],[127,401,250,995],[608,59,1003,613],[259,212,108,723]],[[890,178,172,762],[163,456,492,821],[948,380,937,499],[840,296,584,395],[244,300,44,323]]],
 C:[[[7,2,508,903],[241,3,675,526],[87,5,405,712],[753,7,1,975],[160,11,551,325],[988,13,311,277]],[[2,1002,508,527],[3,758,675,639],[5,515,405,408],[7,934,1,683],[11,377,551,807],[13,975,311,748]],[[2,508,176,286],[3,675,898,48],[5,405,488,905],[7,1,694,2],[11,551,629,656],[13,311,772,492]],[[2,13,660,886],[3,11,520,448],[5,19,871,251],[7,23,351,571],[11,5,312,125],[13,3,440,490]]],
 mh:[128,"985b34b953089877274d6ce53c3baf0016e57a3cda354860df5aeb27ba870385"],
 hh:[1296,"d01d5b45522b03229f74fc1780de365a32f0553ff10be6996e9872afae1ed602"],
 mp:[964,720,974,342],hp:[836,183,55,983]}
];
const H=x=>require("node:crypto").createHash("sha256").update(JSON.stringify(x)).digest("hex");
const L=[3,5,6,17,57,121];
function check(a,b,label){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);}
for (const v of DATA){
 coretype=v.ty;
 const mm=cases(v.B,v.O,4,"mix"),hh=cases(v.B.slice(0,5),v.O,6,"three");
 if(!mm||!hh)throw Error("zero start");
 check([mm.length,H(mm)],v.mh,"mixed start mismatch");
 check([hh.length,H(hh)],v.hh,"third start mismatch");
 const mp=[],hp=[];
 for(let i=0;i<v.C.length;i++){
   let C=v.C[i];if(C.some(w=>sc(w,i)!==7))throw Error("wrong literal fiber");
   check(fiber(C,i),C,"rational point row binding");
   mp.push(residueH(v.B,C.slice(0,4),L.slice(0,4),i,2));
   hp.push(residueH(v.B.slice(0,5),C,L,i,3));
 }
 check(mp,v.mp,"mixed pole mismatch");check(hp,v.hp,"third pole mismatch");
 console.log(JSON.stringify({P,distinguishedTailType:v.ty,mixedStart:v.mh,codim3Start:v.hh,mixedPole:mp,codim3Pole:hp}));
}
