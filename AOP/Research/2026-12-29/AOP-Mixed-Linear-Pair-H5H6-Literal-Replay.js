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

// Packed literal witness format (fixed-width base36 two chars per nonnegative integer):
// record=[h,a,b,c,t,seed,vs,markFree,normalFree,logs]
// log=[e,K,rank,want,pivotProduct,beta,pivotCols,pivotRows].
// vs=q×S actual chart scalars; normalFree=q×h bases free column indices in ambient;
// markFree=q quotient-dual coordinate indices; beta=K×e literal relation rows.
function dec(s){if(s.length%2)throw Error('bad packed length');let out=[];for(let i=0;i<s.length;i+=2){let x=parseInt(s.slice(i,i+2),36);if(!Number.isInteger(x)||x<0||x>=P)throw Error('bad packed value');out.push(x)}return out}
function mat(s,r,c){let xs=dec(s);if(xs.length!==r*c)throw Error('bad packed matrix shape');return Array.from({length:r},(_,i)=>xs.slice(i*c,(i+1)*c))}
function equal(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error('literal replay mismatch')}
function mixedCoords(full,pair){let rows=[],S=3+full.length+pair.length;for(let z=0;z<8;z++){let a=[];for(let k=0;k<3;k++)if(z&(1<<k))a.push(k);rows.push(a)}for(let l=0;l<full.length;l++){let k=3+l,[a,b]=full[l];rows.push([k],[k,a],[k,b],[k,a,b])}for(let l=0;l<pair.length;l++){let k=3+full.length+l;rows.push([k],[k,...pair[l]])}return {rows,S,b0:rows.length}}
function verifyOneMixed(raw){let [h,a,b,c,t,seed,vs0,markFree0,normalFree0,logs]=raw;
 if(a+b+c!==h-1||t<1||t>=h||seed!==0x234fa+h*10007+a*1039+b*503+t*97)throw Error('coverage/seed');
 let full=[...Array.from({length:a},()=>[0,1]),...Array.from({length:b},()=>[0,2]),...Array.from({length:c},()=>[1,2])],pair=Array.from({length:t},()=>[0]);
 let {rows,S,b0}=mixedCoords(full,pair),q=S+h;if(b0!==2*q)throw Error('shape');
 let vs=mat(vs0,q,S),next=rng(seed);equal(vs,Array.from({length:q},()=>Array.from({length:S},next)));
 let pm=vs.map(v=>rows.map(I=>mon(v,I))),M=nul(pm,b0);if(M.r!==q)throw Error('mark rank');equal(M.free,dec(markFree0));
 let normalFree=mat(normalFree0,q,h),L=vs.map((v,i)=>{let ds=Array.from({length:S},(_,j)=>rows.map(I=>I.includes(j)?mon(v,I.filter(k=>k!==j)):0)),N=nul(pm.concat(ds),b0);if(N.basis.length!==h)throw Error('normal rank');equal(N.free,normalFree[i]);return N.basis.map(w=>M.free.map(k=>w[k]))});
 let expected=[];for(let e=1;e<=h;e++)for(let K of new Set([Math.floor(e*q/h),Math.ceil(e*q/h)]))expected.push([e,K]);equal(logs.map(z=>z.slice(0,2)),expected);
 for(let log of logs){let [e,K,rank,want,det,bs,pc,pr]=log;let beta=mat(bs,K,e);equal(beta,Array.from({length:K},()=>Array.from({length:e},next)));let A=[];for(let i=0;i<K;i++)for(let v of L[i])A.push(beta[i].flatMap(b=>v.map(x=>mod(b*x))));let R=rr(A,e*q);if(want!==Math.min(h*K,e*q)||rank!==want||R.r!==rank||R.det!==det)throw Error('weighted rank/pivots');equal(R.piv,dec(pc));equal(R.rowIds,dec(pr));}
 return logs.length;
}
function verifyMixedRaw(raw,h){let expected=[];for(let a=0;a<h;a++)for(let b=0;b<h-a;b++)for(let t=1;t<h;t++)expected.push([h,a,b,h-1-a-b,t]);equal(raw.map(w=>w.slice(0,5)),expected);let tests=0;for(let w of raw)tests+=verifyOneMixed(w);return {h,cores:raw.length,tests,ok:true}}
function parts(S,k=1,a=[]){let out=[];if(S===0){if(a.length>=3)out.push(a);return out}for(let i=k;i<=S;i++)out.push(...parts(S-i,i,a.concat(i)));return out}
function verifySmallComplement(saved){let fresh=[];for(let h=5;h<=6;h++){let ar=[];for(let S=5;S<h+2;S++)ar.push(...parts(S));ar.forEach((a,i)=>fresh.push(actualTest(h,a,0x6a12fc+h*10007+i*65537)))}equal(fresh,saved);if(fresh.length!==33||fresh.filter(z=>z.ok).length!==31)throw Error('unexpected complement');for(let z of fresh.filter(z=>!z.ok)){equal(z.a,[1,1,z.h-1]);equal(z.log.filter(x=>x.rank!==x.want).map(x=>x.e),[z.h-1]);}return {formats:33,allD:31,exceptions:[[5,2,2,5,5],[6,2,2,6,6]],ok:true}}
// Usage: concatenate parsed shard arrays in manifest order, split by h,
// verifyMixedRaw(raw.filter(z=>z[0]===5),5), verifyMixedRaw(raw.filter(z=>z[0]===6),6);
// verifySmallComplement(parsed replay).
