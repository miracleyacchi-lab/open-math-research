// Independent replay: recover multilinear coefficients by Mobius inversion on {0,1}^m.
const assert=x=>{if(!x)throw Error('assert')};
const pow=(b,e)=>BigInt(b)**BigInt(e), prod=a=>a.reduce((x,y)=>x*y,1n), abs=x=>x<0n?-x:x;
const bits=x=>{let n=0;while(x){n+=x&1;x>>>=1}return n};
function audit(b,par,w,C,sel,B=1n){
  const n=w.length,kids=w.map(()=>[]),roots=[];
  par.forEach((p,i)=>(p<0?roots:kids[p]).push(i));
  const ids=[...sel].sort((x,y)=>x-y), m=ids.length, c=b===2?3:2;
  let masks=[],bound=[];
  for(let i=0;i<n;i++){
    masks[i]=(sel.has(i)?1<<ids.indexOf(i):0)|kids[i].reduce((x,j)=>x|masks[j],0);
    bound[i]=BigInt(C[i])*(sel.has(i)?1n:pow(b,w[i]))*prod(kids[i].map(j=>bound[j]));
  }
  function evalAt(vals){
    let A=[];for(let i=0;i<n;i++)A[i]=BigInt(C[i])*(sel.has(i)?vals[ids.indexOf(i)]:pow(b,w[i]))*prod(kids[i].map(j=>A[j]))-1n;
    return [...A,B*prod(roots.map(j=>A[j]))];
  }
  const table=Array.from({length:1<<m},(_,mask)=>evalAt(ids.map((_,j)=>BigInt(mask>>j&1))));
  const actual=evalAt(ids.map(i=>pow(b,w[i])));
  for(let j=0;j<m;j++)for(let mask=0;mask<(1<<m);mask++)if(mask>>j&1)
    for(let i=0;i<=n;i++)table[mask][i]-=table[mask^(1<<j)][i];
  for(let i=0;i<=n;i++){
    const top=i===n?(1<<m)-1:masks[i], L=table[top][i],norm=table.reduce((a,row)=>a+abs(row[i]),0n),k=bits(top);
    assert(L>0n); if(i<n){assert(L<=bound[i]);assert(k?norm<=pow(c,k)*L-1n:norm===L&&L===actual[i])}
    else {assert(norm<=pow(c,k)*L);assert(L<=B*prod(C.map(BigInt))*pow(b,w.reduce((a,x,j)=>a+(sel.has(j)?0:x),0)))}
    let value=0n;for(let mask=0;mask<(1<<m);mask++)value+=table[mask][i]*pow(b,ids.reduce((a,j,k)=>a+((mask>>k&1)?w[j]:0),0));assert(value===actual[i]);
  }
  return actual;
}
let state=20261220;function rnd(n){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%n}
let count=0;
for(const b of [2,3,5,11])for(let t=0;t<400;t++){
 const n=1+rnd(8),par=[],w=[],C=[],sel=new Set();
 for(let i=0;i<n;i++){
  par.push(i===n-1||rnd(3)===0?-1:i+1+rnd(n-i-1));w.push(b===2?1+rnd(7):rnd(7));
  C.push((b===2?[1,3,5,7]:[2,4,8,16])[rnd(4)]);if(w[i]>0&&rnd(2)===0)sel.add(i);
 }
 if(!sel.size)w.forEach((x,i)=>{if(x>0)sel.add(i)});
 audit(b,par,w,C,sel,b===2?1n:2n);count++;
}
console.log('synthetic polynomial forests',count);
const fixtures=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],...[7,11,13,19,37,79,109,157,313].map(p=>[p,1])]];
function vp(x,b){let k=0;while(x%b===0n){x/=b;k++}return k}
let sc=0,sub=0;
for(const f of fixtures){
 assert(prod(f.map(([p,e])=>pow(p,e)+1n))===2n*prod(f.map(([p,e])=>pow(p,e))));
 const special=f.filter(([p,e])=>p===2||e>=2), ordinary=f.filter(([p,e])=>p!==2&&e===1).map(([p])=>p).sort((x,y)=>x-y);
 const seen=new Set();for(const [b,N] of special){
  const parents=new Map();const src=pow(b,N)+1n;
  function visit(p,q){assert(!seen.has(p));seen.add(p);parents.set(p,q);for(const c of ordinary)if((p+1)%c===0)visit(c,p)}
  for(const p of ordinary)if(src%BigInt(p)===0n)visit(p,-1);
  const S=[...parents.keys()].sort((x,y)=>x-y),par=S.map(p=>parents.get(p)===-1?-1:S.indexOf(parents.get(p))),w=S.map(p=>vp(BigInt(p+1),BigInt(b)));
  const C=S.map((p,i)=>BigInt(p+1)/(pow(b,w[i])*prod(S.filter(q=>parents.get(q)===p).map(BigInt)))),B=src/prod(S.filter(p=>parents.get(p)===-1).map(BigInt));
  if(w.reduce((a,x)=>a+x,0)>N)continue;sc++;
  const pos=w.map((x,i)=>x>0?i:-1).filter(i=>i>=0);
  for(let mask=1;mask<(1<<pos.length);mask++){
   const U=new Set(pos.filter((_,j)=>mask>>j&1)),actual=audit(b,par,w,C,U,B),W=[...U].reduce((a,i)=>a+w[i],0),mn=Math.min(...[...U].map(i=>w[i])),c=b===2?3:2;
   assert(actual.at(-1)===src);assert(pow(b,W+mn)<=2n*pow(c,U.size)*pow(b,N));
   if(U.size===1)assert(2*mn<=N+(b===2?2:0));sub++;
  }
 }
 assert(seen.size===ordinary.length);
}
console.log('exact known UPN source forests',sc,'nonempty subsets',sub);
function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true}
function modpow(b,e,p){b=BigInt(b);p=BigInt(p);let x=1n;for(;e>0;e>>=1,b=b*b%p)if(e&1)x=x*b%p;return x}
let pairs=0;
for(const b of [3,5,7,11,13,17,19])for(let h=1;h<=5;h++)for(let w=1;w<=5;w++){
 const p=Number(pow(2,h)*pow(b,w)-1n);if(!prime(p))continue;
 for(let e=1;e<=60;e++)if(modpow(b,e,p)===BigInt(p-1)){
  assert(h===1&&modpow(2,2*e,p)===1n);if(b%3===2)assert(w%2===0&&modpow(2,e,p)===1n);
  let k=Math.floor((2*e+w)/(2*w)),r=e-k*w;assert(2*Math.abs(r)<=w);
  const E=r>=0?pow(2,k)+pow(b,r):1n+pow(2,k)*pow(b,-r);
  assert(E%BigInt(p)===0n&&pow(b,w)<=pow(2,2*k+2));pairs++;
 }
}
console.log('mixed root-leaf congruence pairs',pairs);
