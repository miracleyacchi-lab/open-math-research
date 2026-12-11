// Exact sparse BigInt coefficient check; independently of local Python subset replay.
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function val2(a){if(a<0n)a=-a;let v=0n;while(a%2n===0n){a/=2n;v++;}return v}
function mul(a,b){const c=new Map();for(const [i,u] of a)for(const [j,v] of b)c.set(i+j,(c.get(i+j)||0n)+u*v);return new Map([...c].filter(([i,v])=>v!==0n))}
function ok(b){if(!b)throw Error("assert")}
let F=0,V=0,A=0,R=0;
for(let n=1;n<=7;n++){
 const par=Array(n);
 function visit(i){
  if(i<n){for(let j=i+1;j<=n;j++){par[i]=j;visit(i+1)}return;}
  const child=Array.from({length:n},(_,i)=>Array.from({length:i},(_,j)=>j).filter(j=>par[j]===i));
  const s=[],h=[],d=[],f=[];
  for(const c of child){s.push(1+c.reduce((a,j)=>a+s[j],0));h.push(Math.max(0,...c.map(j=>h[j]+1)))}
  const E=n*(n+1),C=BigInt(n*(E+2)+1),K=C**BigInt(Math.max(...h))+1n;
  for(let i=0;i<n;i++){
   const base=K-C**BigInt(h[i]),rest=child[i].reduce((a,j)=>a+d[j],0n);
   let k;for(let t=0;t<=E;t++){let w=base+BigInt(t),D=w+rest;if((D-1n)%BigInt(s[i])===0n&&!d.includes(D)){k=w;break}}
   ok(k!==undefined);const D=k+rest;d.push(D);ok(gcd(D,BigInt(s[i]))===1n);
   let p=new Map([[k,2n]]);for(const j of child[i])p=mul(p,f[j]);p.set(0n,-1n);f.push(p);
   ok(p.get(D)===2n**BigInt(s[i]));ok([...p.values()].reduce((a,b)=>a+b,0n)===1n);
   for(const [a,c] of p){ok(a<=D);if(a!==0n&&a!==D)ok(D*val2(c)>BigInt(s[i])*a)}
   for(const q of [3n,5n,7n,11n,13n,17n]){ok([...p.values()].reduce((a,b)=>a+b,0n)%q===1n);ok((p.get(0n)+q)%q===q-1n);R++}
   V++;A+=p.size;
  }
  F++;
 }visit(0);
}
const output=JSON.stringify([F,V,A,R]);if(output!=="[5913,40319,152605,241914]")throw Error(output);console.log(output);
