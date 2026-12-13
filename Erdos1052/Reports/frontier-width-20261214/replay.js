// Independent intrinsic prime closure, rational integer arithmetic.
const assert=x=>{if(!x)throw Error('assert')};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const rat=(a,b)=>{let g=gcd(a,b);return [a/g,b/g]};
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const fac=n=>{let f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let k=0;while(n%p===0){n/=p;k++}f.push([p,k])}if(n>1)f.push([n,1]);return f};
const prime=n=>n>=2&&fac(n).length===1&&fac(n)[0][1]===1;
function close(p){let rows=new Map(),todo=[p];while(todo.length){let v=todo.pop();if(rows.has(v)||v===2||v===5||!prime(v))return null;let m=1,ch=[];for(let [q,k] of fac(v+1)){if(q===2||q===5)m*=q**k;else{if(k!==1)return null;ch.push(q)}}rows.set(v,{m,ch});todo.push(...ch)}return rows}
let stats={forests:0,prefixes:0,recurrence:0};
function check(rows){let P=[...rows.keys()].sort((a,b)=>a-b),par=new Map;for(let [p,v] of rows)for(let q of v.ch){assert(!par.has(q));par.set(q,p)}const pure=p=>rows.get(p).ch.length===1&&rows.get(p).m===2;
let E=new Set;for(let p of P){if(!pure(p)||!par.has(p))E.add(p);if(!pure(p))for(let q of rows.get(p).ch)E.add(q)}E=[...E].sort((a,b)=>a-b);stats.forests++;
for(let B of [2,...E]){let ev=E.filter(q=>q<=B),S=P.filter(q=>q<=B),F=S.filter(q=>!par.has(q)||par.get(q)>B);let R=[1n,1n],D=1n,seeds=[];for(let p of S)R=mul(R,[BigInt(p+1),BigInt(p)]);for(let p of F){let s=p;if(par.has(p)&&pure(par.get(p))){R=mul(R,[BigInt(p),BigInt(p-1)]);while(pure(s))s=rows.get(s).ch[0];D*=BigInt(s-1)}else D*=BigInt(p);seeds.push(s)}let cap=ev.slice(ev.length-F.length).reduce((a,p)=>a*BigInt(p),1n);assert(new Set(seeds).size===F.length&&seeds.every(s=>ev.includes(s)));assert(D%R[1]===0n&&D<=cap);stats.prefixes++}}
let pool=[];for(let p=3;p<=10000;p+=2){let r=close(p);if(r){pool.push(r);check(r)}}for(let i=0;i<pool.length;i++){let a=pool[i],b=pool[(i*31+17)%pool.length];if([...a.keys()].every(p=>!b.has(p)))check(new Map([...a,...b]))}
// Independent BigInt enumeration of width profiles; evaluate exact bound by cross multiplication.
const D=32n;function walk(u,S,A,j){let V=S+D;assert(V*A[1]<=8n*D*2n**BigInt(j-1)*A[0]);stats.recurrence++;if(j===8)return;for(let r=1;r<=j;r++){let z=u.slice(j-r).reduce((a,b)=>a+b,0n)+2n*D+2n*BigInt(j);z=[z,2n*V,2n*D*2n**BigInt(j+1)-V].reduce((a,b)=>a<b?a:b);let d=2n*3n**BigInt(r);walk([...u,z],S+z,mul(A,[d-1n,d]),j+1)}}walk([2n*D],2n*D,[1n,1n],1);console.log(JSON.stringify(stats));
