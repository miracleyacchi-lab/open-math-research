// Independent trial factorization and BigInt fixed-point outward rounding.
const B=1000000,S=10n**15n;
function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true;}
function factors(n){let f=[];for(let d=2;d*d<=n;d+=(d===2?1:2))while(n%d===0){f.push(d);n/=d;}if(n>1)f.push(n);return f;}
const desc=new Map(),leaves=[];
for(let p=625;p<=B;p+=2){if(!prime(p))continue;const ch=factors(p+1).filter(q=>q!==2&&q!==5);let a=new Set([p]),good=true;for(const q of ch){if(!desc.has(q)||[...desc.get(q)].some(x=>a.has(x))){good=false;break;}for(const x of desc.get(q))a.add(x);}if(good){desc.set(p,a);if(!ch.length)leaves.push(p);}}
function ck(x){if(!x)throw Error('check failed');}
function ceil(a,b){return (a+b-1n)/b;}
ck(desc.size===63&&leaves.length===17);
// Direct sum over w: sum over h of the permitted parity above B+1.
let tnum=0n;for(let w=0,pw=1n;pw<=BigInt(B+1);w++,pw*=5n){let h=w%2===0?1:2;while((2n**BigInt(h))*pw<=BigInt(B+1))h+=2;tnum+=ceil(8n*S,3n*2n**BigInt(h)*pw);}
let w=0,pw=1n;while(pw<=BigInt(B+1)){pw*=5n;w++;}
// all h>=1 for remaining w, ignoring parity (outward upper bound).
tnum+=ceil(5n*S,2n*pw);const T=ceil(tnum*BigInt(B+2),BigInt(B));
const first=leaves.slice(0,6),surv=[];
// A = (2^18+1)/2^18 * 626/625
const an=(2n**18n+1n)*626n,ad=2n**18n*625n;
ck(an*623n<ad*624n);
ck(an*625n*2n**54n*5n**41n>ad*626n*(2n**54n+1n)*(5n**41n+1n));
for(let mask=0;mask<64;mask++){let ex=first.filter((_,i)=>!(mask&(1<<i)));let upper=T+ceil(2n*S*BigInt(leaves.length-ex.length),BigInt(B));for(const [p,a] of desc)if(!ex.some(x=>a.has(x)))upper+=ceil(S,BigInt(p));let num=1n,den=1n;for(let i=0;i<6;i++)if(mask&(1<<i)){num*=BigInt(first[i]+1);den*=BigInt(first[i]);}if(upper*626n>=S&&num*ad<=den*an)surv.push(mask);}
const minimal=surv.filter(m=>!surv.some(t=>t!==m&&(t&m)===t)).sort((a,b)=>a-b);
ck(surv.length===19&&JSON.stringify(minimal)===JSON.stringify([2,5,57]));
let orders=[];for(const p of [1249,1279,2557,5113])for(const b of [2,5]){let v=1,k=0;do{v=v*b%p;k++;}while(v!==1);orders.push(k);}ck(JSON.stringify(orders)==='[156,624,639,639,2556,2556,426,1704]');ck((2n**26n+1n)%157n===0n);ck((2n**142n+1n)%569n===0n&&prime(569));ck(2*1249-1===11*227&&2*5113-1===25*409);ck(2*1279-1===2557&&2*2557-1===5113);
console.log('eligible',desc.size,'leaves',leaves.length,'patterns',surv.length,'minimal masks',minimal,'orders',orders);console.log('PASS');
