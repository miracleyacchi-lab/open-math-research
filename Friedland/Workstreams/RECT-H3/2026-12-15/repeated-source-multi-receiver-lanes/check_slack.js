const A=5,B=44,C=48,R=112,P=1009,n=2,E=A*B-R;
const mod=x=>((x%P)+P)%P;
function inv(x){let y=1;for(let a=P-2;a;a>>=1,x=mod(x*x))if(a&1)y=mod(y*x);return y}
function rref(rows,N){
 const W=rows.map(x=>x.slice()), pivot=[];
 for(let j=0,r=0;j<N&&r<W.length;j++){
  let u=r;while(u<W.length&&W[u][j]===0)u++;if(u===W.length)continue;
  [W[r],W[u]]=[W[u],W[r]];const d=inv(W[r][j]);for(let k=j;k<N;k++)W[r][k]=mod(W[r][k]*d);
  for(let i=0;i<W.length;i++)if(i!==r&&W[i][j]){
   const z=W[i][j];for(let k=j;k<N;k++)W[i][k]=mod(W[i][k]-z*W[r][k]);
  }
  pivot.push(j);r++;
 }
 return {W,pivot};
}
function quotient(rows,N){
 const {W,pivot}=rref(rows,N), free=Array.from({length:N},(_,i)=>i).filter(j=>!pivot.includes(j));
 if(pivot.length!==rows.length)throw Error("radial rank");
 return {d:free.length,project:x=>free.map(j=>mod(x[j]-pivot.reduce((a,k,i)=>a+x[k]*W[i][j],0)))};
}
const seeded=15918331;
let state=seeded;function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%P}
const labels=[], own=Array.from({length:A},()=>[]);
const perBlock=[];
for(let block=0;block<C/3;block++){
 const J=[(2*block)%A,(2*block+1)%A],H=Array.from({length:A},(_,i)=>i).filter(h=>!J.includes(h));
 const indices=[];
 for(let l=0;l<3;l++)for(const h of l===0?H:J){
  const i=labels.length;
  labels.push({block,h,l,w:h+1,y:Array.from({length:B},rand),v:Array.from({length:A},rand)});
  own[h].push(i);indices.push(i);
 }
 perBlock.push(indices);
}
if(labels.length!==R)throw Error("owner count");
const Q=own.map(L=>quotient(L.map(i=>labels[i].y),B)), off=Q.map((q,i)=>Q.slice(0,i).reduce((a,k)=>a+k.d,0));
const tensor=(x,y)=>x.flatMap(u=>y.map(v=>mod(u*v)));
const xs=labels.map(v=>v.v.map((t,j)=>mod(t+(v.h===j))));
const qAB=quotient(labels.map((v,i)=>tensor(xs[i],v.y)),A*B);
function lane(vec,l,w){
 const row=Array(3*E).fill(0);
 for(let j=0;j<E;j++){
  row[l*E+j]=vec[j];
  if(l===0){row[E+j]=mod(w*vec[j]);row[2*E+j]=mod(w*w*vec[j]);}
  else row[j]=mod(w*vec[j]);
 }
 return row;
}
function embed(y,g){const out=Array(E).fill(0);y.forEach((v,k)=>out[off[g]+k]=v);return out}

function echelonRank(rows,N){
 const W=rows.map(x=>Int32Array.from(x)); let r=0;
 for(let j=0;j<N&&r<W.length;j++){
  let u=r;while(u<W.length&&!W[u][j])u++;if(u===W.length)continue;
  [W[r],W[u]]=[W[u],W[r]];const d=inv(W[r][j]);for(let k=j;k<N;k++)W[r][k]=W[r][k]*d%P;
  for(let i=r+1;i<W.length;i++)if(W[i][j]){
   const z=W[i][j];for(let k=j;k<N;k++)W[i][k]=(W[i][k]+P-z*W[r][k]%P)%P;
  }
  r++;
 }
 return r;
}
let normalized=[],actual=[];
for(let b=0;b<C/3;b++){
 const nq=[], raw=[];
 for(const i of perBlock[b]){
  const {h,l,w,y,v}=labels[i];
  for(let j=0;j<Q[h].d;j++){const a=Array(E).fill(0);a[off[h]+j]=1;nq.push(lane(a,l,w));}
  for(let g=0;g<A;g++)if(g!==h)nq.push(lane(embed(Q[g].project(y),g),l,w));
  for(const j of own[h])if(j!==i){
   const yy=labels[j].y,vv=labels[j].v,
   a=Q.flatMap((q,g)=>q.project(yy).map(u=>mod(u*(vv[g]-v[g]))));
   nq.push(lane(a,l,w));
  }
  for(let j=0;j<A;j++){const a=Array(A).fill(0);a[j]=1;raw.push(lane(qAB.project(tensor(a,y)),l,w));}
  for(let j=0;j<B;j++){const a=Array(B).fill(0);a[j]=1;raw.push(lane(qAB.project(tensor(xs[i],a)),l,w));}
 }
 normalized.push(echelonRank(nq,3*E));
 actual.push(echelonRank(raw,3*E));
}
if(normalized.some(x=>x!==3*E)||actual.some(x=>x!==3*E))throw Error("rank deficiency");
console.log(JSON.stringify({P,seeded,normalized,actual,full:R*C+actual.reduce((a,x)=>a+x,0),expected:A*B*C}));
