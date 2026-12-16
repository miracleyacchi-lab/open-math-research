// Independent sieve, trial factorization, and rational atanh series.
const S=10n**12n,ceil=(n,d)=>(n+d-1n)/d, max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
function logs(p,k=12n){
 const x=2n*BigInt(p)+1n;let lo=0n,hi=0n;
 for(let j=0n;j<k;j++){const d=(2n*j+1n)*x**(2n*j+1n);lo+=2n*S/d;hi+=ceil(2n*S,d);}
 hi+=ceil(2n*S*x*x,(2n*k+1n)*x**(2n*k+1n)*(x*x-1n));return [lo,hi];
}
const [l2,h2]=logs(1,20n),LOW=l2-ceil(S,2n**16n)-ceil(S,5n**8n),HI=h2;
function data(T){
 const prime=new Uint8Array(T+2).fill(1);prime[0]=prime[1]=0;
 for(let p=2;p*p<=T+1;p++)if(prime[p])for(let k=p*p;k<=T+1;k+=p)prime[k]=0;
 const primes=[];for(let p=3;p<=T;p+=2)if(prime[p])primes.push(p);
 const C=new Map(),L=new Map();
 for(const p of primes){if(p===5)continue;let v=p+1;while(v%2===0)v/=2;while(v%5===0)v/=5;
 const cs=[];for(const r of primes){if(r*r>v)break;while(v%r===0){cs.push(r);v/=r;}}if(v>1)cs.push(v);
 if(new Set(cs).size!==cs.length||cs.includes(13)||(cs.includes(7)&&p!==13))continue;C.set(p,cs);L.set(p,logs(p));}
 let B=ceil(5n*S,2n**60n)+ceil(5n*S,5n**31n);
 const small=primes.filter(p=>p<=1000).map(BigInt);
 for(let h=1n;h<=60n;h++)for(let w=0n;w<=30n;w++){
 const v=2n**h*5n**w;if(v>BigInt(T+1)&&small.every(p=>(v-1n)%p!==0n))B+=ceil(4n*S,v);}
 return {C,L,B};
}
function forest(T,D,q,omit3=false){
 const {C,L,B}=D,A=new Map();for(const [p,cs] of C){
 if((p===3&&omit3)||(p!==3&&p%3!==1&&p!==q))continue;
 if(cs.some(c=>!A.has(c)||(c===3&&p!==q)))continue;A.set(p,cs);}
 if((q&&!A.has(q))||!A.has(13))return null;
 const ps=[...A.keys()],up=new Map(ps.map(p=>[p,[]])),dp=new Map();
 for(const [p,cs] of A)for(const c of cs)up.get(c).push(p);
 const base=p=>p===13?0n:ceil(2n*S,BigInt(Math.max(T,2*p-2)));
 for(const p of ps.slice().reverse()){let u=base(p);for(const v of up.get(p))u=max(u,dp.get(v));dp.set(p,L.get(p)[1]+u);}
 const leaves=ps.filter(p=>A.get(p).length===0);
 const cap=(cut,roots)=>{let s=B;for(const p of leaves)if(p>cut)s+=dp.get(p);for(const p of roots){if(p===13)continue;let u=base(p);for(const v of up.get(p))if(v>cut)u=max(u,dp.get(v));s+=min(u,ceil(2n*S,BigInt(Math.max(cut,2*p-2))));}return s;};
 return {A,ps,cap};
}
function envelope(T,D,q,omit3=false){const f=forest(T,D,q,omit3);return f?f.cap(0,[]): -1n;}
const D3=data(3000),late=envelope(3000,D3,0),none=envelope(3000,D3,0,true);
if(late>=LOW||none>=LOW)throw Error('late/no3');
console.log('late parent/no 3 upper',String(late),String(none),'lower',String(LOW));
const qs=[...D3.C].filter(([q,cs])=>q%3===2&&cs.includes(3)).map(([q])=>q),T=30000,D=data(T),res=qs.filter(q=>envelope(T,D,q)>=LOW);
if(res.join(',')!=='11,23,29,47,59,113')throw Error('set');console.log('candidate parent set',qs.length,res);
const q=113,{A,ps,cap}=forest(T,D,q),req=new Set([3,7,13,q,...A.get(q)]);let nodes=0,surv=0;
function rec(i,roots,lo,hi,sel){nodes++;if(lo>HI)return;if([...req].every(z=>sel.has(z))&&hi+cap(T,roots)>=LOW)surv++;
 for(let j=i;j<ps.length;j++){const p=ps[j];if([...req].some(z=>z<p&&!sel.has(z))||hi+cap(p-1,roots)<LOW)break;const cs=A.get(p);if(cs.every(c=>roots.has(c))){const r=new Set(roots);cs.forEach(c=>r.delete(c));r.add(p);rec(j+1,r,lo+D.L.get(p)[0],hi+D.L.get(p)[1],new Set([...sel,p]));}}}
rec(0,new Set(),0n,0n,new Set());if(surv!==0)throw Error('prefix');console.log('q=113 exact prefix',nodes,surv);
function pow(a,b,p){let x=1n;while(b){if(b%2n)x=x*a%p;a=a*a%p;b/=2n;}return x;}
function order(a,p){for(let j=1n;j<p;j++)if(pow(a,j,p)===1n)return Number(j);throw Error('order');}
const orders=res.map(q=>order(2n,BigInt(q)));if(orders.join(',')!=='10,11,28,23,58,28')throw Error('orders');
for(const [a,b,p] of [[5n,2n,13n],[2n,6n,13n],[2n,10n,41n],[2n,14n,29n],[2n,14n,113n]])if(pow(a,b,p)!==p-1n)throw Error('witness');
if(42%7||14%7)throw Error('7');console.log('orders',orders,'PASS');
