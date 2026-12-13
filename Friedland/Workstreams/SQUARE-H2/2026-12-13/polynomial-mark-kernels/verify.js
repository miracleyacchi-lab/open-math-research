'use strict';
function verify(rows) {
 const P=1009, mod=x=>((x%P)+P)%P, ck=(x,msg)=>{if(!x)throw Error(msg)};
 function pow(a,n){let z=1;while(n){if(n%2)z=z*a%P;a=a*a%P;n=Math.floor(n/2)}return z}
 function product(ts){let f=[1];for(const t of ts){let g=Array(f.length+1).fill(0);for(let i=0;i<f.length;i++){g[i]=mod(g[i]-t*f[i]);g[i+1]=mod(g[i+1]+f[i])}f=g}return f}
 function elim(input,n){let M=input.map(r=>r.slice()),p=0;for(let j=0;j<n&&p<M.length;j++){let i=p;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[i],M[p]]=[M[p],M[i]];let inv=pow(M[p][j],P-2);for(let v=j;v<M[p].length;v++)M[p][v]=M[p][v]*inv%P;for(let i=p+1;i<M.length;i++){let s=M[i][j];if(!s)continue;for(let v=j;v<M[i].length;v++)M[i][v]=mod(M[i][v]-s*M[p][v])}p++}return {rank:p,M}}
 function basis(b,c,ts,own){
  let s=b-1, k=ts.length, dim=b*c, K=[], add=(v,j,l,x)=>v[j*c+l]=mod(v[j*c+l]+x);
  const zero=()=>Array(dim).fill(0);
  if(own<0){
   for(let j=0;j<c-1;j++){let v=zero();add(v,s,j,1);add(v,0,j+1,-1);K.push(v)}
   let f=product(ts);
   for(let l=0;l<=s*c-k;l++){let v=zero();for(let e=0;e<f.length;e++){let n=e+l,j=Math.min(c-1,Math.floor(n/s));add(v,n-s*j,j,f[e])}K.push(v)}
  }else{
   let t=ts[own],v0=pow(t,s),f=product(ts.filter((_,i)=>i!==own));
   for(let l=0;l<s*(c-1)-(k-1);l++){let v=zero();for(let e=0;e<f.length;e++){
    let n=e+l,u=n%s,w=Math.floor(n/s),x=f[e];
    add(v,u+1,w+1,x);add(v,u,w+1,-t*x);add(v,u+1,w,-v0*x);add(v,u,w,t*v0*x)
   }K.push(v)}
  }return K
 }
 function core(a,h,k){
  let ts=Array.from({length:k},(_,i)=>pow(11,i)),Y=ts.map(t=>Array.from({length:h},(_,u)=>pow(t,u))),Z=ts.map(t=>Array.from({length:h},(_,v)=>pow(t,(h-1)*v)));
  ck(new Set(ts).size===k&&new Set(ts.map(t=>pow(t,h-1))).size===k,"distinct nodes");
  let K=Array.from({length:a},(_,i)=>basis(h,h,ts,i<k?i:-1));
  return {Y,Z,K}
 }
 let profiles=[],count=0,conditions=0,cache=new Map();
 for(const [a,m,h,seed] of rows){
  let r=Math.floor((a*m*m+a+2*m-3)/(a+2*m-2)),q=(m-h)/2,k=r-a*q,d=a*(a-2*h-2)+4*k,N=a*h*h-k*(a+2*h-2);
  ck(h>=2&&k>=0&&k<=a&&k<=(h-1)**2+1&&Number.isInteger(q)&&q*d>=N,"range");
  let {Y,Z,K}=core(a,h,k);ck(K.reduce((n,v)=>n+v.length,0)===N,"dimension");
  for(let i=0;i<a;i++){
   let key=[h,k,i<k?i:-1].join(":");if(cache.has(key))continue;
   let Ki=K[i],eq=Y.map((y,t)=>y.flatMap(x=>Z[t].map(z=>x*z%P)));
   if(i<k)for(let j=0;j<h;j++){eq.push(Array.from({length:h*h},(_,v)=>Math.floor(v/h)===j?Z[i][v%h]:0));eq.push(Array.from({length:h*h},(_,v)=>v%h===j?Y[i][Math.floor(v/h)]:0))}
   for(let v of Ki)for(let e of eq){ck(mod(v.reduce((s,x,j)=>s+x*e[j],0))===0,"kernel");conditions++}
   ck(elim(Ki,h*h).rank===Ki.length,"independence");ck(elim(eq,h*h).rank+Ki.length===h*h,"exact dimension");cache.set(key,true);count+=Ki.length;
  }profiles.push({a,m,h,k,q,d,N,seed})
 }
 // Independent small actual supported-row tests with NEW mark factors.
 function rng(s){return n=>Array.from({length:n},()=>{s=(Math.imul(1664525,s)+1013904223)>>>0;return (s>>>8)%P})}
 function local(a,h,Y,Z,K,f){
  const H=h+2,bd=[];for(let i=0;i<a;i++)for(let j=0;j<H;j++)for(let l=0;l<H;l++)if(j<2||l<2)bd.push([i,j,l]);
  function row(fn){let v=bd.map(([i,j,l])=>mod(fn(i,j,l)));for(let i=0;i<a;i++){let u=Array.from({length:h*h},(_,p)=>mod(fn(i,2+Math.floor(p/h),2+p%h)));for(let w of K[i])v.push(mod(w.reduce((s,x,j)=>s+x*u[j],0)))}return v}
  let M=[];
  for(const p of f){let x=p.slice(0,a),y=p.slice(a,a+H),z=p.slice(a+H);for(let u=0;u<a;u++)M.push(row((i,j,l)=>i===u?y[j]*z[l]:0));for(let u=0;u<H;u++){M.push(row((i,j,l)=>j===u?x[i]*z[l]:0));M.push(row((i,j,l)=>l===u?x[i]*y[j]:0))}}
  for(let t=0;t<Y.length;t++)for(let u=0;u<2;u++){M.push(row((i,j,l)=>i===t&&j===u&&l>=2?Z[t][l-2]:0));M.push(row((i,j,l)=>i===t&&l===u&&j>=2?Y[t][j-2]:0))}
  let e=elim(M,bd.length);if(e.rank!==bd.length)return null;return e.M.slice(e.rank).map(v=>v.slice(bd.length)).filter(v=>v.some(x=>x));
 }
 let samples=[];
 for(let p of profiles.filter(x=>[[9,9],[9,10],[8,10],[11,12],[10,10]].some(y=>x.a===y[0]&&x.m===y[1]))){
  let {a,m,h,k,q,d,N,seed}=p,{Y,Z,K}=core(a,h,k),draw=rng(seed);draw(2*k*h);
  let L=Math.ceil((h*h-k)/d),pool=[],width=a+2*h+4,ok=true;
  for(let j=0;j<L;j++){let v=draw(a*width),f=Array.from({length:a},(_,i)=>v.slice(i*width,(i+1)*width)),S=local(a,h,Y,Z,K,f);if(S===null){ok=false;break}pool.push(S)}
  if(!ok){samples.push({a,m,stage:"border_failed"});continue}
  let w=rng(173)(q*a).map(x=>1+x%1008),stack=[];
  for(let j=0;j<q;j++){let weights=K.flatMap((v,i)=>v.map(()=>w[j*a+i]));for(let u of pool[j%L])stack.push(u.map((x,i)=>x*weights[i]%P))}
  let rank=elim(stack,N).rank;samples.push({a,m,N,rank,templates:L,passed:rank===N});
 }
 return {profiles:profiles.length,unique_core_profiles:new Set(profiles.map(x=>[x.h,x.k].join(":"))).size,unique_slice_kernels:cache.size,independent_basis_vectors:count,kernel_equation_checks:conditions,expanded_core_columns:profiles.reduce((s,x)=>s+x.N,0),samples}
}
if (require.main === module) {const fs=require('fs'), crypto=require('crypto');const path=process.argv[2];if(!path)throw Error('pass diagonal-stack/inputs.json');const b=fs.readFileSync(path);const h=crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(h!=='80373c5c120f5cab62d05b445ef569d8ee586bd5')throw Error('input blob mismatch');console.log(JSON.stringify(verify(JSON.parse(b)),null,2));}
module.exports=verify;
