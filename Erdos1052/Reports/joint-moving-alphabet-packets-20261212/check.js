function replay(){
 const ok=(v)=>{if(!v)throw Error("assertion")};
 const eq=(a,b)=>ok(a===b);
 function fac(n){let a=[];for(let p=2n;p*p<=n;p+=p===2n?1n:2n){let e=0;while(n%p===0n){n/=p;e++}if(e)a.push([p,e])}if(n>1n)a.push([n,1]);return a}
 function ds(n){return fac(n).reduce((v,[p,e])=>v.flatMap(d=>Array.from({length:e+1},(_,j)=>d*p**BigInt(j))),[1n]).sort((a,b)=>a<b?-1:a>b?1:0)}
 function phi(n){return fac(n).reduce((a,[p])=>a/p*(p-1n),n)}
 function packets(beta,b,u){let q=new Map();for(let d of ds(u)){let v=beta**(b*d)+1n;for(let c of ds(d))if(c!==d){let z=q.get(c);eq(v%z,0n);v/=z}q.set(d,v)}return q}
 function groups(b,u,d0){let g=[{d:[1n],m:b,R:1n}];let fc=new Map(fac(d0));for(let [p,j] of fac(u)){let c=fc.get(p)||0;let next=[];for(let a of g){next.push({d:a.d.flatMap(d=>Array.from({length:c+1},(_,i)=>d*p**BigInt(i))),m:a.m*p**BigInt(c),R:a.R});for(let i=c+1;i<=j;i++)next.push({d:a.d.map(d=>d*p**BigInt(i)),m:a.m*p**BigInt(i-1),R:a.R*p})}g=next}return g}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function add([a,b],[c,d]){let n=a*d+b*c,m=b*d,g=gcd(n,m);return [n/g,m/g]}
 let out={tensor_identities:0,partition_checks:0,selected_counts:0,cut_checks:0,known_upn:0,actual_packet_balances:0,actual_leaf_checks:0,smooth_count_tail:0,constant_checks:0};
 for(let beta of [2n,3n,5n,7n])for(let b of [1n,2n,4n])for(let u=1n;u<=49n;u+=2n){let P=packets(beta,b,u);for(let d0 of ds(u)){let G=groups(b,u,d0),used=new Set();let select=0,hit=0;for(let g of G){ok(g.m>=b*d0);ok(g.d.length<=ds(d0).length);let v=1n,D=0n,has=false;for(let d of g.d){ok(!used.has(d));used.add(d);v*=P.get(d);D+=b*phi(d);if(d%3n===1n){select++;has=true}}if(has)hit++;eq(D,g.m*phi(g.R));eq(v,packets(beta,g.m,g.R).get(g.R));out.tensor_identities++}eq(used.size,P.size);ok(select<=hit*ds(d0).length);out.partition_checks++;out.selected_counts++}}
 for(let u=1n;u<=399n;u+=2n)for(let M of [2n,3n,5n,10n,20n,40n,80n]){if(u<M)continue;let f=fac(u),d0=f.find(([p])=>p>=M)?.[0];if(d0===undefined){d0=1n;outer:for(let [p,e] of f)for(let i=0;i<e;i++){d0*=p;if(d0>=M)break outer}ok(d0<M*M)}else eq(ds(d0).length,2);eq(u%d0,0n);ok(d0>=M);out.cut_checks++}
 for(let n of [6n,60n,90n,87360n,146361946186458562560000n]){
  let f=fac(n),S=new Set(f.filter(([p,e])=>p===2n||e>=2).map(([p])=>p)),P=new Set(f.filter(([p])=>!S.has(p)).map(([p])=>p));eq(f.reduce((a,[p,e])=>a*(p**BigInt(e)+1n),1n),2n*n);out.known_upn++;
  let used=new Set();for(let [beta,e0] of f.filter(([p])=>S.has(p))){let b=1n,u=BigInt(e0);while(u%2n===0n){u/=2n;b*=2n}for(let [d,Q] of packets(beta,b,u)){let c=new Map([...S].map(r=>[r,0n])),roots=[];for(let [r,e] of fac(Q)){if(S.has(r))c.set(r,BigInt(e));else{eq(e,1);ok(P.has(r));roots.push(r)}}let Fnum=1n,Fden=1n;while(roots.length){let p=roots.pop();ok(P.has(p)&&!used.has(p));used.add(p);Fnum*=p+1n;Fden*=p;let leaf=true;for(let [r,e] of fac(p+1n)){if(S.has(r))c.set(r,c.get(r)+BigInt(e));else{eq(e,1);roots.push(r);leaf=false}}if(leaf){ok(fac(p+1n).every(([r])=>S.has(r)));out.actual_leaf_checks++}}
   let prod=1n;for(let [r,e] of c)prod*=r**e;eq(Q*Fnum,Fden*prod);if(beta!==2n)ok([...c].some(([r,e])=>r!==beta&&e>0n));out.actual_packet_balances++;
  }}eq(used.size,P.size)
 }
 for(let S of [[2n],[2n,3n],[2n,5n],[2n,3n,7n],[2n,5n,11n]])for(let m=2;m<=16;m+=2){
  let limit=2n**BigInt(m),vals=[1n];for(let p of S){let z=[];for(let v of vals)for(let t=v;t<=limit*16n;t*=p)z.push(t);vals=z}eq(new Set(vals).size,vals.length);
  let low=vals.filter(v=>v<=limit&&v%2n===0n).length;
  ok(BigInt(low)<=BigInt(m)*S.slice(1).reduce((a,p)=>{let e=0,t=1n;while(t*p<=limit){t*=p;e++}return a*BigInt(e+1)},1n));
  let sum=[0n,1n];for(let v of vals)if(v>limit)sum=add(sum,[1n,v]);ok(sum[0]*2n**BigInt(m/2)<=sum[1]*4n**BigInt(S.length));out.smooth_count_tail++;
 }
 for(let h=1;h<=20;h++){let C=2n*30n**BigInt(h+3)*BigInt(h)**5n*2n**BigInt(h);for(let L=2n;L<=100n;L++){let M=64n*C*L;ok(M>=8n*BigInt(h)+16n);ok(M/4n-1n>C*(5n*L+14n));out.constant_checks++}}
 return out
}
const result=replay();if(JSON.stringify(result)!==JSON.stringify(replay()))throw Error('repeat mismatch');console.log(JSON.stringify(result));
