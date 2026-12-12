// Compact exact arithmetic replay; synthetic controls, not proof or UPN search.
const out=(function replay(){
 const count={polynomials:0,coefficient_controls:0,dyadic_proper:0,joint:0,even_group_blocks:0,positive_cuts:0,packet_aggregate:0};
 const abs=x=>x<0n?-x:x,mod=(x,m)=>((x%m)+m)%m,pow=(b,e)=>BigInt(b)**BigInt(e),prod=a=>a.reduce((u,v)=>u*v,1n);
 const check=(x,m)=>{if(!x)throw Error(m)};
 let seed=314159;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 function bits(n){let c=0;for(;n;n>>=1)c+=n&1;return c}
 function values(c,n){const a=c.slice();for(let j=0;j<n;j++)for(let s=0;s<1<<n;s++)if(s>>j&1)a[s]+=a[s^(1<<j)];return a}
 function coeff(a,n,p){const b=a.slice();for(let j=0;j<n;j++)for(let s=0;s<1<<n;s++)if(s>>j&1)b[s]=mod(b[s]-b[s^(1<<j)],p);return b}
 for(const p of [2,5])for(const k of [1,2])for(let i=0;i<48;i++){
  const n=6+rnd(4),M=p**k,P=BigInt(p),m=BigInt(M),c=Array.from({length:1<<n},(_,s)=>s?BigInt(rnd(41)-20)*pow(p,bits(s)-1):0n),a=values(c,n);
  const g=coeff(a.map(x=>mod(x,m)===0n?1n:0n),n,P);
  for(let s=0;s<g.length;s++){if(bits(s)>=M)check(g[s]===0n,"degree");count.coefficient_controls++}
  if(p===2&&n>M){let ok=false;for(let s=1;s<a.length;s++)if(!(s&1)&&n-bits(s)<=M&&mod(a[s],m)===0n){ok=true;break}check(ok,"reserved dyadic");count.dyadic_proper++}
  count.polynomials++;
 }
 function zeroBlocks(a,L,identity,combine,key){
  const rem=a.slice(),blocks=[];
  while(rem.length>=L){let z=identity,seen=new Map([[z.toString(),0]]),hit=false;for(let i=0;i<L;i++){z=combine(z,key(rem[i]));if(seen.has(z.toString())){const j=seen.get(z.toString());blocks.push(rem.splice(j,i-j+1));hit=true;break}seen.set(z.toString(),i+1)}check(hit,"prefix")}
  return {blocks,rem}
 }
 // Linear mod 2^k and nonlinear degree-valued mod 5 (abstract fixtures).
 for(let i=0;i<48;i++){
  const n=11+rnd(5),M=2,m=2n,linear=Array.from({length:n},()=>BigInt(rnd(11)-5)),items=Array.from({length:n-1},(_,j)=>j+1),{blocks}=zeroBlocks(items,M,0n,(a,b)=>mod(a+b,m),j=>linear[j]);
  const c=Array.from({length:1<<blocks.length},(_,s)=>s?BigInt(rnd(21)-10)*pow(5,bits(s)-1):0n),a=values(c,blocks.length);let ok=false;
  for(let s=1;s<a.length;s++)if(blocks.length-bits(s)<=4&&mod(a[s],5n)===0n){const B=blocks.filter((_,j)=>s>>j&1).flat();check(n-B.length<=10&&mod(B.reduce((a,j)=>a+linear[j],0n),m)===0n,"joint");ok=true;break}
  check(ok,"joint selection");count.joint++;
 }
 // Positive sibling cuts, with all labels coprime to 10.
 for(let i=0;i<96;i++){
  const k=i%4,l=i%3===0?1:0,D2=2**k+1,M5=5**l,D=D2*M5,n=D+2+rnd(8),t=1+rnd(3),w=rnd(2),m2=pow(2,t+k),m5=pow(5,w+l);
  const leaves=Array.from({length:n},(_,j)=>{let h=t+rnd(5),u=w+rnd(3),x=pow(2,h)*pow(5,u)-1n;while(x<3n||x%5n===0n){h++;x=pow(2,h)*pow(5,u)-1n}return {j,x,h,u}});
  const rest=leaves.slice(1),blocks=[];
  while(rest.length>=D2){const a=rest.slice(0,D2);let hit=null;for(let s=1;s<1<<D2;s++)if(bits(s)%2===0&&mod(prod(a.filter((_,j)=>s>>j&1).map(v=>-v.x)),m2)===mod(1n,m2)){hit=a.filter((_,j)=>s>>j&1);break}check(hit,"even 2-group");const set=new Set(hit);for(let j=rest.length-1;j>=0;j--)if(set.has(rest[j]))rest.splice(j,1);blocks.push(hit);count.even_group_blocks++}
  const pp=zeroBlocks(blocks,M5,mod(1n,m5),(a,b)=>mod(a*b,m5),b=>mod(prod(b.map(v=>-v.x)),m5)),B=pp.blocks.flat(2),set=new Set(B);
  check(B.length>0&&n-B.length<=D&&B.length%2===0,"positive omissions");
  const m=2n*pow(5,i%2),C=1n,Q=C*(m*prod(leaves.map(v=>v.x))-1n),R=C*(m*prod(leaves.filter(v=>!set.has(v)).map(v=>v.x))-1n),smooth=C*m*prod(leaves.map(v=>v.x+1n)),mass=prod(B.map(v=>v.x+1n));
  check(1n<R&&R<Q&&R*mass<=smooth,"positive norm");
  const M=m2*m5* m; // ancestor includes m; redundant prime powers allowed
  check(mod(Q-R,M)===0n,"propagation");
  let lambda=mod(Q,M);if(lambda<=1n)lambda+=M;check(lambda<=R&&lambda*mass<=smooth,"local residue");
  count.positive_cuts++;
  // Exact local multiplication of two copies of the inequalities (arithmetic only).
  check(lambda*lambda*mass*mass<=smooth*smooth,"aggregate");count.packet_aggregate++;
 }
 return count;
})();
console.log(JSON.stringify(out));
