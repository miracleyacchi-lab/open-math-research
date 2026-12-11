function audit(){
const assert=(b)=>{if(!b)throw Error("assertion failed")};
const fixture=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
const mul=(xs)=>xs.reduce((a,b)=>a*b,1n);
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const add=([a,b],[c,d])=>{const x=a*d+b*c,y=b*d,g=gcd(x,y);return [x/g,y/g]};
let groups=0,shells=0,intervals=0,selected=0;
for(const f of fixture){
 const p=f.map(([q])=>BigInt(q)), z=f.map(([q,e])=>BigInt(q)**BigInt(e)), h=f.map(([q,e],i)=>q===2||e>=2?i:-1).filter(i=>i>=0);
 assert(mul(z.map(x=>x+1n))===2n*mul(z));const assigned=new Set();let ratios=[];
 for(const j of h){
  let arr=[j];for(let k=0;k<arr.length;k++)for(let i=0;i<p.length;i++)if(!h.includes(i)&&(z[arr[k]]+1n)%p[i]===0n){assert(!assigned.has(i));assigned.add(i);arr.push(i)}
  let u=mul(arr.map(i=>z[i]+1n)),v=mul(arr.map(i=>z[i])),g=gcd(u,v);u/=g;v/=g;assert(u>v&&u<=2n*v);
  const powers=h.map(i=>{let e=0;for(const a of arr){let w=z[a]+1n;while(w%p[i]===0n){e++;w/=p[i]}}return e});
  assert(mul(h.map((i,k)=>p[i]**BigInt(powers[k])))*v===z[j]*u);
  if(j!==0){assert(f[j][1]-powers[h.indexOf(j)]>=1&&powers[0]>=1)}
  ratios.push([u,v]);groups++;
 }
 assert(assigned.size+h.length===p.length&&mul(ratios.map(t=>t[0]))===2n*mul(ratios.map(t=>t[1])));
 const [s,d]=ratios.map(([u,v])=>[u-v,v]).reduce(add,[0n,1n]);assert(s<=d)
}
for(const Q of [3,5,8,13,25,50,80])for(let D=1;D<=5;D++)for(let V=1;V<=5;V++){
 const n=BigInt(V*D*Q);let M=1n;while(M*M<n)M++;
 const best=new Map(),low=new Set();
 for(let x=1;x<=D;x++)for(let k=0;k<V;k++){
  const u=3n**BigInt(k),pw=q=>BigInt(q)**BigInt(x);
  let used=0;
  for(let A=u; A<2n*pw(2*Q); A*=2n){
   function first(pred){let a=Q+1,b=2*Q+1;while(a<b){let m=Math.floor((a+b)/2);if(pred(m))b=m;else a=m+1}return a}
   const lo=first(q=>(M+1n)*pw(q)>=M*A),hi=first(q=>pw(q)>=A);
   if(lo<hi){used++;intervals++;assert(BigInt(hi-lo-1)*BigInt(x)*M<=BigInt(2*Q));for(let q=lo;q<hi;q++)low.add(q)}
   const start=first(q=>2n*pw(q)>A);
   for(let q=start;q<hi;q++){const b=pw(q),a=A-b,old=best.get(q);if(!old||a*old[1]<b*old[0])best.set(q,[a,b])}
  }
  assert(used<=x+2)
 }
 assert(BigInt(low.size)*M<=BigInt(3*V*D*D)*M+6n*n);
 let sum=[0n,1n],count=0;
 const sorted=[...best].sort((a,b)=>{const d=a[1][0]*b[1][1]-b[1][0]*a[1][1];return d<0n?-1:d>0n?1:a[0]-b[0]});
 for(const [,s] of sorted){const z=add(sum,s);if(z[0]<=z[1]){sum=z;count++}}
 assert(BigInt(count)*M<=BigInt(3*V*D*D)*M+6n*n+M*M);
 selected+=count;shells++
}
return {fixtures:fixture.length,groups,shells,nonempty_intervals:intervals,selected}
}
console.log(JSON.stringify(audit()));
