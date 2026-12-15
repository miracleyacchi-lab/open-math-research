/* Exact combinatorial DP for the residual proof-gate candidates; not tensor testing. */
const fs=require('node:fs');
const old=JSON.parse(fs.readFileSync(process.argv[2]||'remainder.json','utf8'));
function costs(g,H,v){
 const k=Math.max(0,Math.min(g,H,Math.floor((g+H-v)/2))),l=Math.min(g,H,k+1);
 return Math.min((g-k)*(H-k)+k*v,(g-l)*(H-l)+l*v);
}
function prove([a,b,c,A]){
 const L=a+b-2,E=2*L-A,r=a*b-E,T=2*c-r,g=a-5,m=Math.floor(g/2),f=a+1-A;
 if(T===0)return {parts:[],fill:c};
 const typ=[];
 for(let e=1;e<=T;e++){
  const q=Math.floor(L*e/A);
  for(const v of (L*e%A===0?[q]:[q,q+1])){
   const n=2*v-e,h=v-e,s=L*e-A*v,D=Math.max(0,f*e-n);
   if(n>b||v<=e||m*h<D)continue;
   if(e===1){if(Math.ceil(n/f)>=v||b-n+Math.min(f,n)-v<s)continue;}
   else if(b-2<s||b*e-n-v+1<s)continue;
   if(s<0&&(m*h<D-s||b*e<2*n))continue;
   typ.push({e,v,n,h,s});
  }
 }
 const lb=Math.ceil(L*T/A),ub=c;
 const cap=(1n<<BigInt(ub+1))-1n;
 const clip=(1n<<BigInt(lb))-1n;
 const masks=typ.map((_,i)=>1n<<BigInt(i));
 const cache=new Set;
 function walk(mask){
  if(cache.has(mask))return null;
  cache.add(mask);
  const allowed=typ.map((_,i)=>i).filter(i=>(mask&masks[i])!==0n);
  const R=Array(T+1).fill(0n);R[0]=1n;
  for(let j=1;j<=T;j++){
   let h=0n;
   for(const i of allowed){const {e,v}=typ[i];if(e<=j)h|=R[j-e]<<BigInt(v);}
   R[j]=h&cap;
  }
  if((R[T]&~clip)===0n)return null;
  let sum=lb;while((R[T]&(1n<<BigInt(sum)))===0n)sum++;
  let t=T,w=sum;const used=[];
  while(t){
   const i=allowed.find(i=>{const {e,v}=typ[i];return e<=t&&v<=w&&(R[t-e]&(1n<<BigInt(w-v)))!==0n;});
   if(i===undefined)throw Error('bad trace');
   used.push(i);t-=typ[i].e;w-=typ[i].v;
  }
  const low=[...new Set(used.filter(i=>typ[i].s>0))],up=[...new Set(used.filter(i=>typ[i].s<0))];
  for(const i of low)for(const j of up){
   const l=typ[i],u=typ[j];
   if(l.n+u.n>b||costs(g,u.h,l.v)<=l.s-u.s-2)
     return walk(mask^masks[i])||walk(mask^masks[j]);
  }
  return {parts:used.map(i=>[typ[i].e,typ[i].v]),fill:c-sum};
 }
 return walk((1n<<BigInt(typ.length))-1n);
}
const closed=[],residue=[];
for(const x of old.residue){
 const p=prove(x);
 if(p)closed.push({format:x,...p});
 else residue.push(x);
}
console.log(JSON.stringify({input:old.residue.length,closed:closed.length,remaining:residue.length,certificates:closed,residue},null,2));
