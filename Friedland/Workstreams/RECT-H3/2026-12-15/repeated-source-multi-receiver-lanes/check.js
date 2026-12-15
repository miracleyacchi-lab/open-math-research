const A=5,B=63,C=69,R=161,P=1009,n=2,k=2,v=k+1,E=A*B-R;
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

const seeds=[88301,91411,195313];
function check(seeded) {
 let state=seeded;function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%P}
 const labels=[], own=Array.from({length:A},()=>[]), bl=[];
 for(let block=0;block<C/v;block++){
  const J=Array.from({length:n},(_,j)=>(block*n+j)%A), H=Array.from({length:A},(_,g)=>g).filter(g=>!J.includes(g)), ids=[];
  for(let l=0;l<v;l++)for(const h of (l===0?H:J)){
   const i=labels.length, z=Array(v).fill(0); z[l]=1;
   if(l===0)for(let t=1;t<=k;t++)z[t]=mod((h+1)**t);
   else z[0]=h+1;
   labels.push({h,z,y:Array.from({length:B},rand),d:Array.from({length:A},rand)});
   ids.push(i); own[h].push(i);
  } bl.push(ids);
 }
 if(labels.length!==R)throw Error("owner count");
 const Q=own.map(L=>quotient(L.map(i=>labels[i].y),B)), off=Q.map((q,i)=>Q.slice(0,i).reduce((a,k)=>a+k.d,0));
 const tensor=(x,y)=>x.flatMap(u=>y.map(v=>mod(u*v)));
 const xs=labels.map(v=>v.d.map((t,j)=>mod(t+(v.h===j))));
 const qAB=quotient(labels.map((v,i)=>tensor(xs[i],v.y)),A*B);
 function stripe(vec,z){return z.flatMap(w=>vec.map(x=>mod(w*x)))}
 function embed(y,g){const out=Array(E).fill(0);y.forEach((u,i)=>out[off[g]+i]=u);return out}
 const actual=[],normalized=[];
 for(const ids of bl){
  const nq=[], raw=[];
  for(const i of ids){
   const {h,z,y,d}=labels[i];
   for(let j=0;j<Q[h].d;j++){const a=Array(E).fill(0);a[off[h]+j]=1;nq.push(stripe(a,z));}
   for(let g=0;g<A;g++)if(g!==h)nq.push(stripe(embed(Q[g].project(y),g),z));
   for(const j of own[h])if(j!==i){
     const yy=labels[j].y,vv=labels[j].d;
     nq.push(stripe(Q.flatMap((q,g)=>q.project(yy).map(u=>mod(u*(vv[g]-d[g])))),z));
   }
   for(let j=0;j<A;j++){const a=Array(A).fill(0);a[j]=1;raw.push(stripe(qAB.project(tensor(a,y)),z));}
   for(let j=0;j<B;j++){const a=Array(B).fill(0);a[j]=1;raw.push(stripe(qAB.project(tensor(xs[i],a)),z));}
  }
  normalized.push(rref(nq,v*E).pivot.length);actual.push(rref(raw,v*E).pivot.length);
 }
 const full=R*C+actual.reduce((a,x)=>a+x,0);
 console.log(JSON.stringify({P,seeded,source_sizes:own.map(x=>x.length),normalized,actual,full,expected:A*B*C}));
 return normalized.every(x=>x===v*E)&&full===A*B*C;
}
if(!seeds.some(check))throw Error("all fixed seeds rank deficient");
