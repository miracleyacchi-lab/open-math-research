'use strict';
// Independent finite checks: direct modular order, modular lift/phase recurrence,
// trial-factor division and exact BigInt, no dependencies.
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const lcm=(a,b)=>a/gcd(a,b)*b;
const pow=(a,n,m)=>{let x=1n;while(n){if(n&1n)x=x*a%m;a=a*a%m;n>>=1n}return x};
function fac(n){let f=new Map();for(let p=2n;p*p<=n;p++)while(n%p===0n){f.set(p,(f.get(p)||0)+1);n/=p}if(n>1n)f.set(n,(f.get(n)||0)+1);return f}
function ord(n){let d=1n,x=2n%n;while(x!==1n){x=x*2n%n;d++}return d}
function valPow2(d,q){let m=q,u=0;while(pow(2n,d,m)===1n){u++;m*=q}return u}
function val(n,q){let u=0;while(n%q===0n){n/=q;u++}return u}
const C={moduli:0,valuation:0,lift_subsets:0,unit_hits:0,unit_saturated:0,virtual_gaps:0,trap_phases:0,ramified_R:0,second_prime_cases:0,entry_profiles:0,entry_hits:0,known_E:0,known_paths:0,known_rows:0};
function ok(b){if(!b)throw Error('assertion')}
const mods=[];for(let i=3n;i<=1501n;i+=2n)mods.push(i);mods.push(3n**8n,5n**6n,7n**4n,1093n,3511n,1093n**2n,3511n**2n,3n*1093n**2n,5n*3511n**2n,1093n*3511n);
for(const A of mods){
 C.moduli++;const f=fac(A),P=ord(A),K=BigInt(A.toString(2).length);ok(P>=K);
 const lift=[],loss=new Map(),sat=new Map();
 for(const [q,m] of f){
  const d=ord(q),s=valPow2(d,q),v=valPow2(P,q);ok(P%d===0n&&gcd(d,q)===1n&&v===s+val(P,q));C.valuation++;
  loss.set(q,Math.min(m,s-1));ok((s>1)===(pow(2n,q-1n,q*q)===1n));
  const mod=2n*q*A,step=pow(2n,P,mod);sat.set(q,(step-1n)%(q*A)===0n);
  if(sat.get(q)){lift.push(q);ok(val(P,q)>=Math.max(0,m+1-s));C.unit_saturated++}
  else for(const start of [1n,2n,P,P+1n,2n*P+3n,5n*P+7n]){
   let j=(start-1n+P-1n)/P;if(j<2n)j=2n;let v=1n+j*P,x=pow(2n,v,mod),hits=0;
   for(let i=0n;i<q;i++,v+=P,x=x*step%mod){const y=(x/A+1n)%(2n*q);if(y===q){ok(start<=v&&v<start+(q+2n)*P);hits++}}
   ok(hits===1);C.unit_hits++;
  }
 }
 function subsets(i,b){if(i===lift.length){ok(P%b===0n);C.lift_subsets++;return}const q=lift[i];subsets(i+1,b);subsets(i+1,b*q**BigInt(f.get(q)-loss.get(q)))}subsets(0,1n);
 let delta=A-(1n<<(K-1n)),r=0n,t=delta;while(t<=A){t*=2n;r++}let s=K+r-1n,R=(1n<<r)-1n;
 ok(r>=2n&&r<=K&&t>A&&t<=2n*A&&((1n<<s)+A-1n)/A===R);C.virtual_gaps++;
 const rf=fac(R);ok(rf.size>1||[...rf.values()][0]===1);
 for(const [q] of rf){const L=A%q!==0n?lcm(P,r):sat.get(q)?P:P*q,mod=2n*q*A;
  ok(pow(2n,L,A*q)===1n);let x=pow(2n,s,mod),z=pow(2n,L,mod);for(let j=0;j<2;j++){x=x*z%mod;ok((x/A+1n)%(2n*q)===q);C.trap_phases++}}
 if([...rf.keys()].every(q=>f.has(q)&&!sat.get(q)&&q>r)){
  ok(A%R===0n&&R*R<=3n*A);C.ramified_R++;
  const Q=[...f.keys()].at(-1);if([...f.keys()].every(q=>q===Q||sat.get(q))){ok(R===Q&&rf.size===1&&rf.get(Q)===1);
   if(R>P){let W=1n;for(const [q,u] of loss)W*=q**BigInt(u);ok(f.get(R)===1&&(P*W)%(A/R)===0n&&R<=3n*P*W)}C.second_prime_cases++}
 }
}
for(let r=2n;r<=12n;r++){const R=(1n<<r)-1n;for(let C0=1n;C0<=64n;C0++){let v=1n;for(let k=0n;k<r;k++,v=v*2n%R){C.entry_profiles+=Number(C0);let d=(-v-C0)%R;if(d<=0n)d+=R;while(d<=C0){ok(4n*C0>=R-1n);C.entry_hits++;d+=R}}}}
for(const [a,e,raw] of [[2n,1n,[3]],[6n,1n,[3,7,13]],[18n,4n,[3,7,11,13,19,37,79,109,157,313]]]){
 const ps=raw.map(BigInt);ok(((1n<<a)+1n)*(5n**e+1n)*ps.reduce((x,p)=>x*(p+1n),1n)==(1n<<(a+1n))*5n**e*ps.reduce((x,p)=>x*p,1n));C.known_E++;
 function walk(p,A,k,d,sides){ok(A*p===(1n<<k)+d&&0n<d&&d<=A&&new Set(sides).size===sides.length);C.known_rows++;
  const f=fac(p+1n),h=BigInt(f.get(2n)),w=BigInt(f.get(5n)||0);f.delete(2n);f.delete(5n);ok([...f].every(([q,m])=>ps.includes(q)&&m===1));
  for(const child of f.size?[...f.keys()]:[1n]){const rest=[...f.keys()].filter(q=>q!==child),Ap=A*5n**w*rest.reduce((x,q)=>x*q,1n),dp=(A+d)>>h;ok((A+d)%(1n<<h)===0n);if(child===1n){ok(Ap===(1n<<(k-h))+dp);C.known_paths++}else walk(child,Ap,k-h,dp,[...sides,...rest])}}
 for(const p of fac((1n<<a)+1n).keys())if(p!==5n)walk(p,((1n<<a)+1n)/p,a,1n,[]);
}
console.log(JSON.stringify(C));
