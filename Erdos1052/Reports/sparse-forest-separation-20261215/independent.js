// Independent exact outward-rounded certificate. No dependencies.
// Discovery-order queue (not the Python size-ordered heap), BigInt witness tests,
// and recursive mask DP with separate interval arithmetic. A probable prime is allowed;
// a composite accepted by the witness filter can only enlarge the relaxation.
'use strict';
const B=1000000000000n, A=60n, SCALE=10n**22n;
const assert=(x,msg='assertion failed')=>{if(!x)throw Error(msg)};
const ceil=(x,y)=>(x+y-1n)/y;
function powmod(a,e,n){let r=1n;a%=n;while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n}return r}
const bases=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n];
const small=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n];
function admissible(n){if(n<2n)return false;for(const p of small){if(n===p)return true;if(n%p===0n)return false}let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}for(const b of bases){if(b%n===0n)continue;let x=powmod(b,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false}return true}
const queue=[], seen=new Set(), leaves=[];
function add(p,mask,l,u){assert(!seen.has(p),'duplicate root candidate');seen.add(p);queue.push({p,mask,l,u})}
for(let h=2n;(1n<<h)-1n<=B;h++) {let p=(1n<<h)-1n;if(admissible(p)){let m=1<<leaves.length;leaves.push(p);add(p,m,(p+1n)*SCALE/p,ceil((p+1n)*SCALE,p))}}
const processed=[];let tests=0;
function upperIndex(x){let l=0,r=processed.length;while(l<r){let m=(l+r)>>1;if(processed[m].p<=x)l=m+1;else r=m}return l}
for(let i=0;i<queue.length;i++){
  const node=queue[i];
  // Every child set is generated once, when its last-discovered child is processed.
  function extend(start,prod,mask,l,u){
    for(let v=2n*prod;v<=B+1n;v*=2n){let p=v-1n;tests++;if(admissible(p))add(p,mask,l*(p+1n)/p,ceil(u*(p+1n),p))}
    let limit=upperIndex((B+1n)/(2n*prod));
    for(let j=start;j<limit;j++){const q=processed[j];if(!(q.mask&mask))extend(j+1,prod*q.p,mask|q.mask,l*q.l/SCALE,ceil(u*q.u,SCALE))}
  }
  extend(0,node.p,node.mask,node.l,node.u);
  processed.splice(upperIndex(node.p),0,node);
}
// Exact tail factor, independently represented as an unreduced rational.
const L=leaves.length, all=(1<<L)-1;
let h=1n;while((1n<<h)-1n<=B)h++;if(h%2n===0n)h++;
const tnum=8n, tden=3n*(1n<<h), mnum=4n,mden=3n*(B+1n);
const den=tden*mden, num=tnum*mden+mnum*tden;
assert(den>num);
const un=(B+2n)**BigInt(L)*den*(B+2n)**2n*((1n<<A)+1n);
const ud=B**BigInt(L)*(den-num)*((B+2n)**2n-1n)*(1n<<A);
const lower=2n*SCALE*ud/un;
const groups=Array.from({length:L},()=>[]), masks=new Set();
for(const p of queue){const j=31-Math.clz32(p.mask&-p.mask);groups[j].push(p);masks.add(p.mask)}
// Lowest remaining leaf first; independently rounded upper-envelope recursion.
const memo=new Map([[0,SCALE]]);
function upper(m){if(memo.has(m))return memo.get(m);const i=31-Math.clz32(m&-m);let out=upper(m^(1<<i));for(const t of groups[i])if((m&t.mask)===t.mask){let v=ceil(t.u*upper(m^t.mask),SCALE);if(v>out)out=v}memo.set(m,out);return out}
let visits=0,hits=0;
function dfs(m,l,u){visits++;if(l>2n*SCALE||u*upper(m)<lower*SCALE)return;if(!m){hits++;return}let i=31-Math.clz32(m&-m);dfs(m^(1<<i),l,u);for(const t of groups[i])if((m&t.mask)===t.mask)dfs(m^t.mask,l*t.l/SCALE,ceil(u*t.u,SCALE))}
dfs(all,SCALE,SCALE);
console.log('B',String(B),'A',String(A),'leaves',leaves.map(String).join(','));
console.log('nodes',queue.length,'groups',masks.size,'parent tests',tests,'visited',visits,'hits',hits);
console.log('rounded lower target',String(lower),'scale',String(SCALE));
assert(hits===0);
// Independently certify the small even exponents by algebraic factorizations
// into factors <=B. For a=2^v*u, enumerate x^(odd)+1 divisors recursively;
// the displayed final factorizations are checked by multiplication.
const fs=[[40,[257n,4278255361n]],[42,[65n,3277n,20647621n]],[44,[17n,353n,2931542417n]],[46,[1385n,1013n,1657n,30269n]],[48,[193n,65537n,22253377n]],[50,[125n,4141n,8101n,268501n]],[52,[17n,858001n,308761441n]],[54,[65n,4033n,68719214593n]],[56,[257n,5153n,54410972897n]],[58,[5n,107367629n,536903681n]]];
// Replace grouped factors by direct divisions where needed, using independent
// arithmetic to obtain the final cofactor; every displayed factor is verified.
for(const [a,arr] of fs){let n=(1n<<BigInt(a))+1n;for(let i=0;i<arr.length-1;i++){assert(n%arr[i]===0n);n/=arr[i]}assert(n<=B&&arr.slice(0,-1).every(x=>x<=B));assert(n===arr[arr.length-1],`grouped factor mismatch ${a}`)}
assert((1n<<39n)+1n<=B);
// odd a>=10 bound = (4/3)^2*(16/15)*(64/63)*1025/1024 times
// the pure large-leaf tail and mixed/repeated factors, exact cross multiply.
const oddTailDen=3072n*mden,oddTailNum=mden+3072n*mnum;
const on=4n*4n*16n*64n*1025n*oddTailDen*(B+2n)**2n;
const od=3n*3n*15n*63n*1024n*(oddTailDen-oddTailNum)*((B+2n)**2n-1n);
assert(on<2n*od);
console.log('small-a products',fs.length,'odd-a cap scaled',String(ceil(on*SCALE,od)));
console.log('PASS');
