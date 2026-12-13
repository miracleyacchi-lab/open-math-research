'use strict';
// Standalone reverse digit-state replay, exact integer arithmetic.
const assert=require('node:assert/strict');
function words(l,classes){
 const out=[];
 for(let x=0;x<2**l;x++){
  const s=x.toString(2).padStart(l,'0');
  const gaps=s.replace(/^0+|0+$/g,'').split('1').slice(1,-1).map(t=>t.length%4);
  if(classes.some(c=>gaps.every(g=>g===c)))out.push(x);
 }return out;
}
function cover(l,C,sgn){
 const N=2**l,W=words(l,C),out=new Uint8Array(N);
 for(const x of W)for(const y of W){const z=(x+sgn*y+N)%N;out[z]=1;out[(z+sgn+N)%N]=1;}
 return [W.length,out];
}
function pred(c,t){
 const a=[];
 if(t===4)a.push([0,4]);else a.push([0,(t+3)%4]);
 if(t===0)a.push([1,4],[1,c]);
 return a;
}
const cache=new Map();
function reverse(l,F,C,sgn){
 const key=C.join()+':'+sgn;
 if(!cache.has(key)){
  const E=[0,-sgn],configs=[];
  for(const c of C)for(const d of C)for(let u=0;u<5;u++)for(let v=0;v<5;v++)for(const e of E)configs.push([c,d,u,v,e]);
  const idx=new Map(configs.map((z,i)=>[z.join(),i]));
  const trans=[0,1].map(bit=>configs.map(([c,d,u,v,e])=>{
   const out=[];
   for(const [a,s] of pred(c,u))for(const [b,t] of pred(d,v)){
    const f=(e-a-sgn*b+bit)/2;
    if(E.includes(f))out.push(idx.get([c,d,s,t,f].join()));
   }return out;
  }));
  cache.set(key,{configs,trans});
 }
 const {configs,trans}=cache.get(key);let active=configs.map((_,i)=>i);
 for(let k=0;k<l;k++){
  const bit=Number((F>>BigInt(k))&1n),next=new Set();
  for(const i of active)for(const j of trans[bit][i])next.add(j);
  active=[...next];if(!active.length)return false;
 }
 return active.some(i=>configs[i][2]===4&&configs[i][3]===4);
}
function bad(l,M,C,sgn){let n=0;for(let j=1;j<M;j++)if(j%5&&!reverse(l,(BigInt(j)<<BigInt(l))/BigInt(M),C,sgn))n++;return n;}
const l=14,N=2**l,[V,plus]=cover(l,[0,2],1),[V2,minus]=cover(l,[0,2],-1);
assert.equal(V,389);assert.equal(V2,V);
const missing=[plus,minus].map(c=>N-c.reduce((a,b)=>a+b,0));assert.deepEqual(missing,[2841,212]);
let small=0;for(let k=1;k<10;k++)for(const C of [[0],[0,2]])for(const sgn of [1,-1]){const [,C0]=cover(k,C,sgn);for(let f=0;f<2**k;f++){assert.equal(reverse(k,BigInt(f),C,sgn),!!C0[f]);small++;}}
assert(212*(4*5**7-10*N)>112*5*N);
const w6=[plus,minus].map(c=>{let b=0;for(let j=1;j<5**6;j++)if(j%5&&!c[Math.floor(j*N/5**6)])b++;return b;});assert.deepEqual(w6,[2147,152]);assert(Math.min(...w6)>112);
const cases=[[1,1,17,4],[1,-1,15,4],[2,1,25,20],[2,-1,26,20],[3,1,29,79],[3,-1,60,96],[4,1,25,378],[4,-1,33,350],[5,1,17,846],[5,-1,17,146]];
const table=cases.map(([w,s,k,b])=>{assert.equal(bad(k,5**w,[0,2],s),b);const cap=Math.floor(8*k*4*5**(w-1)/b);assert(w>=4?b>8*k:cap<=500);return [w,s,k,b,cap];});
assert.equal(cover(7,[0],1)[1][107],0);assert.equal(cover(12,[0],-1)[1][1190],0);assert(5**6>2*2**12);
const alpha=[[1,1,12,1],[1,-1,14,2],[2,1,12,3],[2,-1,18,8],[3,1,12,36],[3,-1,21,12],[4,1,7,523],[4,-1,12,223],[5,1,7,2613],[5,-1,12,908]];
for(const [w,s,k,j] of alpha)assert(j%5&&j<5**w&&!reverse(k,(BigInt(j)<<BigInt(k))/BigInt(5**w),[0],s));
console.log(JSON.stringify({prefix_words:V,missing_bins:missing,small_crosschecks:small,w6,table,alpha_witnesses:alpha.length}));
