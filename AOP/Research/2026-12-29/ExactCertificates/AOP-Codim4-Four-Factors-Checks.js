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
function sc(v,ty,diff=-1){let val=1;for(let j=0;j<3;j++)if(j!==ty && j!==diff) val*=v[j];return (ty!==3&&ty===diff)||diff>=3?0:qmod(val);}



let coreN=15, Utype=0;
function dot(x,y){return qmod(x.reduce((a,b,i)=>a+b*y[i],0))}
function pc(v,diff=-1){
 let x=diff===4?Array(8).fill(0):cub(v,diff);
 const oth=[0,1,2].filter(i=>i!==Utype);
 const M=[[3],[1,2,3],[1,3],[2,3],[4],[...oth,4],[oth[0],4],[oth[1],4]];
 for(let i=0;i<coreN-8;i++){
  let mon=M[i],z=diff<0||mon.includes(diff)?1:0;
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
   let modes=[pc(v,ty),pc(v,3),pc(v,4),diff(f0,f1)];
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
 let ty=rem.flatMap((z,i)=>Array(z).fill(i)),t=ty.length,U=coreN+2*t,S=5+t;
 let vs=B.concat(rem.flatMap((z,i)=>O[i].slice(0,z)));
 for(let e=0;e<t;e++)for(let i=0;i<vs.length;i++)if(i!==e+B.length&&sc(vs[i],ty[e])===sc(vs[e+B.length],ty[e]))return null;
 function F(u,i,d=-1){
  let x=d>=5?Array(coreN).fill(0):pc(u,d);
  for(let e=0;e<t;e++) {
   const uval=+(i===e+B.length);
   if(d>=5)x.push(+(d===e+5),d===e+5?sc(u,ty[e]):0);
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
   if(which==="mix"&&(8+r.reduce((s,x)=>s+x,0))%3===0)continue;
   const d=(which==="mix"?mixedStart:layer4Start)(B,O,r);
   if(!d)return null;
   out.push(d);
 }
 return out;
}
function H(x){return require("node:crypto").createHash("sha256").update(JSON.stringify(x)).digest("hex")}


const D=[
{u:0,
 B:[[657,600,764,526,204],[707,281,672,932,472],[667,669,334,62,749],[20,89,458,73,721],[608,389,842,663,631],[828,528,523,680,391],[368,968,908,171,861],[389,701,534,360,328]],
 O:[[[117,285,566,768,890],[329,935,35,91,112],[598,958,236,806,972],[530,856,400,381,401],[735,956,763,328,757],[630,260,214,684,66],[522,8,457,296,828]],[[526,209,798,530,769],[417,115,231,701,122],[601,936,834,175,700],[435,594,177,290,324],[69,831,844,310,904],[449,870,507,64,86],[87,466,466,435,557]],[[854,58,705,432,609],[42,944,526,1007,818],[806,91,456,931,800],[873,610,563,488,112],[389,406,579,772,495],[189,771,576,957,21],[125,163,748,775,577]]],
 C:[[[402,2,508,971,546],[988,3,675,810,650],[803,5,405,994,4],[728,7,1,314,996],[814,11,551,97,518],[654,13,311,77,75],[529,17,772,830,765],[176,19,319,148,979]],[[2,549,508,299,774],[3,952,675,671,773],[5,464,405,273,580],[7,906,1,268,443],[11,503,551,291,310],[13,25,311,823,531],[17,281,772,379,427],[19,212,319,489,979]],[[2,508,904,563,477],[3,675,53,849,649],[5,405,551,863,672],[7,1,773,813,571],[11,551,438,502,810],[13,311,97,457,232],[17,772,993,970,853],[19,319,426,491,701]]],
 mm:[144,"12ad1c97816fa7f22e54fc620792039df8f82981168a4e575ac563de07a2687f"],
 hh:[512,"35561d4a166e79793e3ab399052d707f709b1543ce0809b74c3bd56805d02671"],
 mp:[130,596,945],hp:[10,678,232]},
{u:1,
 B:[[531,188,389,386,796],[126,341,919,889,342],[637,347,146,68,364],[875,541,489,834,379],[790,951,151,447,202],[397,748,337,200,740],[813,773,74,690,798],[372,851,617,120,678]],
 O:[[[612,376,183,743,769],[860,952,186,457,858],[14,852,256,65,945],[515,756,960,262,657],[102,339,113,719,791],[634,397,346,429,654],[987,674,188,120,272]],[[245,931,459,627,45],[558,987,30,287,566],[329,614,305,866,904],[1002,908,905,602,788],[207,611,249,788,834],[135,272,690,546,789],[524,427,205,45,865]],[[532,111,370,922,37],[814,307,90,747,368],[407,140,77,58,862],[959,344,711,245,654],[800,493,451,590,282],[552,475,207,197,786],[469,283,805,949,661]]],
 C:[[[354,2,508,206,96],[826,3,675,709,816],[153,5,405,553,382],[69,7,1,113,495],[149,11,551,696,695],[65,13,311,683,612],[440,17,772,785,325],[818,19,319,571,673]],[[2,943,508,553,671],[3,68,675,839,511],[5,944,405,635,852],[7,103,1,780,398],[11,728,551,1,479],[13,269,311,574,822],[17,137,772,553,595],[19,956,319,394,344]],[[2,508,722,856,313],[3,675,328,400,566],[5,405,241,69,775],[7,1,96,22,313],[11,551,657,216,44],[13,311,597,248,974],[17,772,333,960,295],[19,319,326,477,618]]],
 mm:[144,"44d910fa9cb01c9af6f1325f4324a23c2af77b7b3a5347f64821d5fdb56c3dbf"],
 hh:[512,"724d303c5a3402e95ac9deb002d889d32a22f0e656a38b75fe1798bb08a985e1"],
 mp:[848,294,646],hp:[392,136,922]}];
function check(x,y,label){if(JSON.stringify(x)!==JSON.stringify(y))throw Error(label);}
const L=[3,5,6,17,57,121,351,709];
for(let v of D){
 Utype=v.u;
 for(let i=0;i<v.C.length;i++)check(fiber(v.C[i],i),v.C[i],"literal rational fiber mismatch");
 coreN=16;const mm=cases(v.B,v.O,6,"mix");if(!mm)throw Error("mixed zero");
 const mp=v.C.map((a,i)=>residueH(v.B,a.slice(0,6),L.slice(0,6),i,3));
 coreN=15;const hh=cases(v.B.slice(0,6),v.O,8,"four");if(!hh)throw Error("fourth zero");
 const hp=v.C.map((a,i)=>residueH(v.B.slice(0,6),a,L,i,4));
 check([mm.length,H(mm)],v.mm,"mixed starts");check(mp,v.mp,"mixed poles");
 check([hh.length,H(hh)],v.hh,"fourth starts");check(hp,v.hp,"fourth poles");
 console.log(JSON.stringify({P,Utype,mixedStarts:v.mm,fourthStarts:v.hh,mixedPole:mp,fourthPole:hp}));
}
