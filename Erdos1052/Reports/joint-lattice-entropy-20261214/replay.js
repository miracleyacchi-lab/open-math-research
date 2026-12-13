'use strict';
const pow=(a,b)=>BigInt(a)**BigInt(b);
function factors(n){let a=[];for(let p=2;p*p<=n;p++){if(n%p===0){let k=0;do{n/=p;k++;}while(n%p===0);a.push([p,k]);}}if(n>1)a.push([n,1]);return a;}
function ds(n){let a=[];for(let i=1;i<=n;i++)if(n%i===0)a.push(i);return a;}
const rad=n=>factors(n).reduce((a,[p])=>a*p,1);
const phi=n=>factors(n).reduce((a,[p,k])=>a*(p-1)*p**(k-1),1);
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a;};
const frac=(a,b=1n)=>{let g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>frac(a*d+b*c,b*d);
const mult=([a,b],[c,d])=>frac(a*c,b*d);
const le=([a,b],[c,d])=>a*d<=b*c;
const eq=(a,b)=>le(a,b)&&le(b,a);
const product=a=>a.reduce((x,y)=>x*y,1n);
const fprod=a=>a.reduce(mult,[1n,1n]);
function ok(x){if(!x)throw Error('check failed');}
function packets(beta,b,u){let mp=new Map();for(let d of ds(u)){let x=pow(beta,b*d)+1n;for(let [e,Q] of mp)if(d%e===0){ok(x%Q===0n);x/=Q;}mp.set(d,x);}return mp;}
function group(u,b){if(u===1)return [[[1],b]];let fs=factors(u),[q,k]=fs.at(-1),v=u/q**k,a=[];for(let d of ds(v)){a.push([[d,d*q],b*q*d/rad(d)]);for(let j=2;j<=k;j++)a.push([[d*q**j],b*q**(j-1)*d/rad(d)]);}return a;}
let out={source_profiles:0,groups:0,packet_identities:0,known_upn:0,actual_groups:0,paid_groups:0,gap_profiles:0};
for(let beta of [2,3,5,7,11,17])for(let b of [1,2,4])for(let u=(beta>2&&b===1?3:1);u<102;u+=2){
 let pp=packets(beta,b,u),gr=group(u,b),seen=[],counts=new Map(),tail=[0n,1n];
 for(let [dd,m] of gr){seen.push(...dd);counts.set(m,(counts.get(m)||0)+1);let Q=product(dd.map(d=>pp.get(d))),D=dd.reduce((s,d)=>s+b*phi(d),0),f=frac(Q,pow(beta,D));
  let d=dd[0],shift=dd.length===2?b*factors(u).at(-1)[0]:b;
  if(dd.length===2){let w=packets(beta,shift,d).get(d);ok(Q===w);ok(D===shift*phi(d));out.packet_identities++;}
  // Verify the Mobius log envelope by the signed radical divisor expansion, independently of packet evaluation.
  let h=rad(d),v=d/h,terms=[0n,1n];for(let z of ds(h))terms=add(terms,frac(1n,pow(beta,shift*v*z)));
  ok(le(terms,frac(1n,pow(beta,m)-1n)));
  // Exact multiplicative counterpart of the same envelope: |f-1| <= product(1+small terms)-1.
  let bound=fprod(ds(h).map(z=>frac(pow(beta,shift*v*z)+1n,pow(beta,shift*v*z))));ok(le(f,bound)&&le([f[1],f[0]],bound));
  tail=add(tail,frac(1n,pow(beta,m)-1n));out.groups++;
 }
 ok(JSON.stringify(seen.sort((a,b)=>a-b))===JSON.stringify(ds(u)));ok(product([...pp.values()])===pow(beta,b*u)+1n);
 if(u>1){let fs=factors(u),q=fs.at(-1)[0];ok(Math.max(...counts.values())<=2**fs.length);ok([...counts.keys()].every(m=>m%q===0));let t=pow(beta,3),cap=frac(2n*t,(t-1n)**2n);ok(le(tail,cap));ok(le(cap,beta===2?frac(1n,2n):frac(1n,pow(beta,2))));}out.source_profiles++;
}
for(let beta of [2,3,5,7,11])for(let M=2;M<=80;M++){if(gcd(BigInt(beta),BigInt(M))!==1n)continue;for(let z=-6;z<=2;z++){let R=z>=0?frac(BigInt(M)*pow(beta,z)):frac(BigInt(M),pow(beta,-z));ok(!eq(R,[1n,1n]));let W=le(R,[1n,1n])?[R[1],R[0]]:R;ok(le(frac(BigInt(M+1),BigInt(M)),W));out.gap_profiles++;}}
let known=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
for(let ff of known){let n=product(ff.map(([p,e])=>pow(p,e)));ok(product(ff.map(([p,e])=>pow(p,e)+1n))===2n*n);let hubs=new Set(ff.filter(([p,e])=>p===2||e>=2).map(([p])=>p)),ord=ff.map(([p])=>p).filter(p=>!hubs.has(p)),owner=new Map(),used=new Set(),inv=[0n,1n],Mtotal=1n,J=0,G=0;
 for(let p of ord){let v=ff.filter(([q,e])=>(pow(q,e)+1n)%BigInt(p)===0n);ok(v.length===1);owner.set(p,v[0][0]);}
 for(let [beta,N] of ff.filter(([p])=>hubs.has(p))){let b=N&-N,u=N/b,pp=packets(beta,b,u),foreign=new Map();
  for(let [d,Q] of pp){let roots=ord.filter(p=>Q%BigInt(p)===0n),todo=[...roots],S=new Set();ok(roots.every(p=>owner.get(p)===beta));while(todo.length){let p=todo.pop();ok(!S.has(p)&&!used.has(p));S.add(p);used.add(p);for(let q of ord)if(owner.get(q)===p)todo.push(q);}let num=Q*product([...S].map(p=>BigInt(p+1))),den=product([...S].map(BigInt));ok(num%den===0n);let B=num/den,M=1n;
   for(let q of hubs){let t=BigInt(q);while(B%t===0n){B/=t;if(q!==beta)M*=t;}}ok(B===1n);if(beta>2)ok(M>1n);foreign.set(d,M);if(M>1n)J++;
  }
  for(let [dd] of group(u,b)){let M=product(dd.map(d=>foreign.get(d)));Mtotal*=M;out.actual_groups++;if(M>1n){inv=add(inv,frac(1n,M));G++;out.paid_groups++;}}
 }
 ok(used.size===ord.length&&J<=2*G&&inv[0]<3n*inv[1]);if(G)ok(Mtotal*3n**BigInt(G)>BigInt(G)**BigInt(G));out.known_upn++;
}
console.log(JSON.stringify(Object.fromEntries(Object.entries(out).sort())));
