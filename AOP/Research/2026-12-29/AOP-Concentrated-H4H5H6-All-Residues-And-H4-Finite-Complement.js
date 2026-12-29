// Concentrated projected core exact finite-field replay.
// No floating arithmetic, no external dependencies; all values from deterministic xorshift32.
// Every tested coefficient is an actual normalized Segre chart monomial or its derivative.
const P=1009;
const mod=x=>((x%P)+P)%P;
let inv=Array(P).fill(0);inv[1]=1;for(let i=2;i<P;i++)inv[i]=mod(-Math.floor(P/i)*inv[P%i]);
function rng(seed){let x=seed>>>0;return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return 1+(x>>>0)%(P-1)}}
function rr(rows,n){const a=rows.map(r=>r.map(mod)), piv=[],rowIds=a.map((_,i)=>i);let det=1,r=0;for(let c=0;c<n&&r<a.length;c++){let i=r;while(i<a.length&&a[i][c]===0)i++;if(i===a.length)continue;if(i!==r){[a[i],a[r]]=[a[r],a[i]];[rowIds[i],rowIds[r]]=[rowIds[r],rowIds[i]];det=mod(-det)}let v=a[r][c];det=mod(det*v);for(let j=c;j<n;j++)a[r][j]=mod(a[r][j]*inv[v]);for(let i=0;i<a.length;i++)if(i!==r&&a[i][c]){let k=a[i][c];for(let j=c;j<n;j++)a[i][j]=mod(a[i][j]-k*a[r][j])}piv.push(c);r++}return {a,piv,r,det,rowIds:rowIds.slice(0,r)}}
function nul(rows,n){let R=rr(rows,n),p=new Set(R.piv),free=Array.from({length:n},(_,i)=>i).filter(i=>!p.has(i));let basis=free.map(c=>{let v=Array(n).fill(0);v[c]=1;for(let i=0;i<R.r;i++)v[R.piv[i]]=mod(-R.a[i][c]);return v});return {basis,free,r:R.r}}
function coords(h,t){
 const x=h+1+t,b=x-1,c=x, rows=[];
 for(let a=0;a<h+1;a++)for(let j=0;j<4;j++){let v=[];if(a>0)v.push(a-1);if(j&1)v.push(b);if(j&2)v.push(c);rows.push(v)}
 for(let a=h+1;a<x;a++){rows.push([a-1],[a-1,b,c])}
 return {rows,S:x+1,q:2*h+2+t,b0:rows.length};
}
const mon=(v,I)=>I.reduce((z,i)=>mod(z*v[i]),1);
function test(h,t,seed){let next=rng(seed),{rows,S,q,b0}=coords(h,t),vs=Array.from({length:q},()=>Array.from({length:S},next));
 let pm=vs.map(v=>rows.map(I=>mon(v,I))),M=nul(pm,b0);if(M.r!==q)throw Error('mark rank');
 let normals=vs.map((v,i)=>{let ds=Array.from({length:S},(_,j)=>rows.map(I=>I.includes(j)?mon(v,I.filter(k=>k!==j)):0)),N=nul(pm.concat(ds),b0);if(N.basis.length!==h)throw Error('normal h');return N.basis.map(w=>M.free.map(c=>w[c]))});
 let log=[];
 for(let e=1;e<=h;e++){
  for(let K of new Set([Math.floor(e*q/h),Math.ceil(e*q/h)])){
   let beta=Array.from({length:K},()=>Array.from({length:e},next));
   let A=[];for(let i=0;i<K;i++)for(let L of normals[i])A.push(beta[i].flatMap(b=>L.map(l=>mod(b*l))));
   let R=rr(A,e*q),want=Math.min(h*K,e*q);log.push({e,K,rank:R.r,want,pivotProduct:R.det});
   if(R.r!==want)return {h,t,seed,ok:false,log};
  }
 }
 return {h,t,seed,ok:true,log};
}
function run(h0,h1){let out=[];for(let h=h0;h<=h1;h++)for(let t=0;t<h;t++){let ok=false;for(let trial=0;trial<3&&!ok;trial++){let seed=0x6af4f00d+h*10007+t*503+trial*65537;let z=test(h,t,seed);out.push(z);ok=z.ok}if(!ok)break}return out}
function actualCoords(a){let rows=[[]],S=0;for(let d of a){let z=[];for(let I of rows){z.push(I);for(let i=0;i<d;i++)z.push(I.concat([S+i]))}rows=z;S+=d}return {rows,S,N:rows.length}}
function actualTest(h,a,seed){let next=rng(seed),{rows,S,N}=actualCoords(a),r=N-S-h,q=S+h; if(r<=0)return {h,a,seed,r,q,unsupported:true};
 const vs=Array.from({length:r},()=>Array.from({length:S},next));const pm=vs.map(v=>rows.map(I=>mon(v,I)));let R=rr(pm,N);if(R.r!==r)throw Error('mark rank '+a);
 let pp=new Set(R.piv),free=Array.from({length:N},(_,i)=>i).filter(i=>!pp.has(i));let normals=vs.slice(0,Math.min(q,r)).map(v=>{let ds=Array.from({length:S},(_,j)=>rows.map(I=>I.includes(j)?mon(v,I.filter(k=>k!==j)):0));let dq=ds.map(D=>free.map(c=>{let z=D[c];for(let i=0;i<r;i++)z=mod(z-D[R.piv[i]]*R.a[i][c]);return z}));let L=nul(dq,q);if(L.basis.length!==h)throw Error('normal rank '+a);return L.basis});
 let log=[];
 function one(e,K){let beta=Array.from({length:K},()=>Array.from({length:e},next)), A=[];for(let i=0;i<K;i++)for(let L of normals[i])A.push(beta[i].flatMap(b=>L.map(l=>mod(b*l))));let R=rr(A,e*q),want=Math.min(h*K,e*q);log.push({e,K,rank:R.r,want,pivotProduct:R.det});}
 if(r>=q)for(let e=1;e<=h;e++)for(let K of new Set([Math.floor(e*q/h),Math.ceil(e*q/h)]))one(e,K);else for(let e=1;e<r;e++)one(e,r);
 return {h,a,seed,r,q,ok:log.every(x=>x.rank===x.want),log};
}

// Exhaustive sorted chart-count complement to concentrated-pool width gate.
function failing(h){let ar=[];function part(mn,a,S){if(a.length>=3){let x=S-a[0]-a[1],t=((S-h-2)%h+h)%h;if(x<h+t)ar.push({a:a.slice(),S,t,x});if(x>=2*h-1)return;}if(S>6*h)return;for(let i=mn;i<=2*h-2;i++)part(i,[...a,i],S+i)}part(1,[],0);return ar.filter(z=>z.S>=5)}
const concentrated=run(4,6);if(concentrated.length!==15||!concentrated.every(z=>z.ok))throw Error('concentrated replay failure');
const small=failing(4).map((z,i)=>actualTest(4,z.a,0x1234abc+i*65537));
if(small.length!==36||small.filter(z=>z.ok).length!==35)throw Error('finite complement replay failure');
const fail=small.filter(z=>!z.ok);
if(JSON.stringify(fail.map(z=>z.a))!==JSON.stringify([[1,1,3]])||fail[0].log.filter(z=>z.rank!==z.want).length!==1||fail[0].log.find(z=>z.rank!==z.want).e!==3)throw Error('unexpected failure');
console.log(JSON.stringify({concentrated,small}));
