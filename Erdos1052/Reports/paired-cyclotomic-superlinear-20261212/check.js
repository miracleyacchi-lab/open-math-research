function replay(){
 const eq=(x,y)=>{if(x!==y)throw Error(`mismatch ${x} ${y}`)},ok=x=>{if(!x)throw Error("assertion")};
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const rat=(n,d)=>{let g=gcd(n,d);return [n/g,d/g]};
 const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),inv=a=>[a[1],a[0]],same=(a,b)=>eq(a[0]*b[1],a[1]*b[0]);
 function fac(n){let out=[];for(let q=2n;q*q<=n;q+=q===2n?1n:2n){if(n%q)continue;let e=0;while(n%q===0n){n/=q;e++}out.push([q,e])}if(n>1n)out.push([n,1]);return out;}
 const divisors=f=>f.reduce((ds,[p,e])=>ds.flatMap(d=>Array.from({length:e+1},(_,j)=>d*p**BigInt(j))),[1n]).sort((a,b)=>a<b?-1:a>b?1:0);
 const phi=d=>fac(d).reduce((v,[p])=>v/p*(p-1n),d),rad=d=>fac(d).reduce((v,[p])=>v*p,1n);
 function norm(beta,b,d){let R=rad(d),m=b*d/R,F=[1n,1n];for(let j of divisors(fac(R))){let A=beta**(m*j),f=[A+1n,A];F=mul(F,fac(R/j).length%2?inv(f):f)}return F}
 function direct(beta,b,d){let Q=new Map();for(let k of divisors(fac(d))){let N=beta**(b*k)+1n;for(let j of divisors(fac(k))){if(j===k)continue;let D=Q.get(j);eq(N%D,0n);N/=D}Q.set(k,N)}return Q.get(d)}
 let count={normalizations:0,pair_identities:0,group_partitions:0,selected_group_controls:0,large_five_margins:0,large_binary_margins:0,known_upn:0,actual_source_instances:0,actual_packets:0,integer_gap_checks:0};
 for(let beta of [2n,5n])for(let b of [1n,2n,4n,8n])for(let d=1n;d<=151n;d+=2n){same(norm(beta,b,d),rat(direct(beta,b,d),beta**(b*phi(d))));count.normalizations++}
 for(let beta of [2n,5n])for(let b of [1n,2n,4n])for(let d=1n;d<=45n;d+=2n)for(let q of [3n,5n,7n,11n,13n,17n])if(d%q!==0n){same(mul(norm(beta,b,d),norm(beta,b,q*d)),norm(beta,b*q,d));count.pair_identities++}
 for(let u=3n;u<=2001n;u+=2n){let f=fac(u),ds=divisors(f),T=ds.length,q=f.at(-1)[0],M=BigInt(Math.floor((T.toString(2).length-1)/2));let seen=new Set(),groups=[];
  if(q>M){for(let d of ds){if(d%q===0n&&d%(q*q)!==0n)continue;let G=d%q===0n?[d]:[d,d*q];groups.push(G);for(let j of G){ok(ds.includes(j)&&!seen.has(j));seen.add(j)}if(G.length===1)ok(d/rad(d)>M)}eq(seen.size,T);ok(2*groups.length>=T);
   for(let mod of [2n,3n,5n]){let S=ds.filter(d=>d%mod===1n),set=new Set(S);ok(2*groups.filter(G=>G.some(d=>set.has(d))).length>=S.length);count.selected_group_controls++}
  }else{let bad=ds.filter(d=>d/rad(d)<=M).length;ok(BigInt(bad)<=M*2n**M)}
  count.group_partitions++;
 }
 for(let k=20n;k<=200n;k++)for(let T of [2n**k,2n**k+1n,2n**(k+1n)-1n]){
  let M=BigInt(Math.floor((T.toString(2).length-1)/2));ok(2n*M*2n**M<=T);ok(T<4n**(M+1n));ok(5n*4n**(M+1n)<=4n*5n**(M+1n));count.large_five_margins++;
  M=BigInt(T.toString(2).length-1);ok(2n*M*2n**((M-1n)/2n)<=T);ok(T<2n**(M+1n));count.large_binary_margins++;
 }
 for(let n of [6n,60n,90n,87360n,146361946186458562560000n]){let f=fac(n),N=f.reduce((s,[p,e])=>s*(p**BigInt(e)+1n),1n);eq(N,2n*n);count.known_upn++;
 let fe=f.find(([p])=>p===5n)?.[1];if(!fe||f.some(([p,e])=>p!==2n&&p!==5n&&e!==1))continue;
 let used=new Set(),P=new Set(f.filter(([p])=>p!==2n&&p!==5n).map(([p])=>p));
 for(let beta of [2n,5n]){let gamma=beta===2n?5n:2n;count.actual_source_instances++;let e=BigInt(f.find(([p])=>p===beta)[1]),b=1n;while(e%2n===0n){e/=2n;b*=2n}
 for(let d of divisors(fac(e))){let Q=direct(beta,b,d),roots=fac(Q).filter(([p])=>p!==gamma).map(([p,k])=>{eq(k,1);ok(P.has(p));return p});
 let H=0n,C=BigInt(fac(Q).find(([p])=>p===gamma)?.[1]||0),F=[1n,1n],queue=[...roots];while(queue.length){let p=queue.pop();ok(!used.has(p)&&P.has(p));used.add(p);F=mul(F,[p+1n,p]);for(let [r,k] of fac(p+1n)){if(r===beta)H+=BigInt(k);else if(r===gamma)C+=BigInt(k);else {eq(k,1);queue.push(r)}}}
 if(beta===5n)ok(C>0n);same(mul([Q,1n],F),[beta**H*gamma**C,1n]);count.actual_packets++;
 }}eq(used.size,P.size)}
 for(let h=1n;h<=140n;h++)for(let z=0n;z<=3n*h;z++)for(let [base,other] of [[2n,5n],[5n,2n]]){let A=base**h,B=other**z;if(2n*A<B||A>2n*B)continue;let diff=A>B?A-B:B-A,max=A>B?A:B;ok(diff>0n);ok(diff*2n*A>=max);count.integer_gap_checks++}
 return count;
}
const a=replay(),b=replay(); if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify(a));
