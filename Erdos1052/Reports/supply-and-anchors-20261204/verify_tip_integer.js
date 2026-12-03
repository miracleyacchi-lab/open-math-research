function enumerate(m,emin,firstMask,maskStep){
const stat={visited:0,complete:0,eligible:0,hit:[]},a2=[1n],a5=[1n], primeCache=new Map(); 
function powtab(t,exp,b){while(t.length<=exp)t.push(t[t.length-1]*b);return t[exp];}
const two=k=>powtab(a2,k,2n),five=k=>powtab(a5,k,5n);
function powmod(a,t,n){let z=1n;while(t){if(t%2n)z=z*a%n;t/=2n;a=a*a%n;}return z;}
function isprime(n){if(primeCache.has(n))return primeCache.get(n);if(n<2n)return false;let ans=true;
for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n<=p)return n===p;if(n%p===0n)return false;}
let d=n-1n,j=0;while(d%2n===0n){d/=2n;++j;}
for(const b of [2n,3n,5n]){let x=powmod(b,d,n);if(x===1n||x===n-1n)continue;let ok=false;
for(let k=1;k<j;k++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok){ans=false;break;}}
if(primeCache.size>200000)primeCache.clear();primeCache.set(n,ans);return ans;}
function v5(a){if(a%4!==2)return 0;let k=1;while(a%5===0){a/=5;k++;}return k;}
function rec(r,prev,tips,used,P,H,W){stat.visited++;const B=two(H)*five(W);if(B>=2n*P)return;
if(!r){stat.complete++;const e=W+v5(H);if(e>=emin){stat.eligible++;if(B*(five(e)+1n)*(two(H)+1n)===two(H+1)*P*five(e))stat.hit.push([H,e]);}return;}
let E=emin;while(B*(five(E)+1n)>=2n*P*five(E))E++;
let a=Math.max(11,H+r);while(two(a+1)*P<=B*(two(a)+1n))a++;
let bestN=0n,bestD=1n;
for(;;a++){const T=two(a+1)*P, denom=B*(two(a)+1n);let e=E;
while(T*five(e)<=denom*(five(e)+1n))e++;
const N=T*five(e),D=denom*(five(e)+1n);
if(bestN===0n||N*bestD<bestN*D){bestN=N;bestD=D;}
if(e===E)break;}
const cap=2n+2n*BigInt(r)*bestN/(bestN-bestD);
if(cap<=prev)return;
let minW=0,zero=true;
if(r===1){const h=cap.toString(2).length+1;
function max5(A){let k=0;while(five(k+1)<=A)k++;return 1+k;}
zero=W+max5(cap+BigInt(H+h))>=emin;minW=Math.max(1,emin-W-max5(BigInt(H+h+2)));
if(!zero&&2n*five(minW)>cap+1n)return;}
for(let mask=0;mask<2**tips.length;mask++){if(r===m-2&&mask%maskStep!==firstMask)continue;const open=[];let J=1n,k=0;tips.forEach((v,i)=>{if(mask&(1<<i)){J*=v;k++;}else{open.push(v);}});
const Z=P/J;
for(let w=zero?0:minW;2n*J*five(w)<=cap+1n;w=(r===1&&w===0?minW:w+1)){const X=J*five(w);
for(let h=1,b=2n*X-1n;b<=cap;h++,b=2n*b+1n){if(b<=prev||(h===1&&k+w===1)||used.includes(b)||!isprime(b))continue;
let path=[],z=b;for(let l=0;!used.includes(z)&&isprime(z);l++,z=2n*z-1n){path.push(z);
if(two(H+h+l)*five(W+w)>=2n*Z*z)break;
rec(r-1,b,open.concat(z),used.concat(path),Z*z,H+h+l,W+w);}}}}}
rec(m-2,5n,[3n],[3n,5n],3n,2,0);return stat;}

// Pass exponent floor followed by requested anchor counts.
const [floor, ...anchors] = process.argv.slice(2).map(Number);
if (!(floor >= 2) || anchors.some(m => !Number.isInteger(m) || m < 2 || m > 74)) {
    throw Error("Use: node verify_tip_integer.js <exponent floor> <anchor counts>");
}
for (const m of anchors) console.log(m, JSON.stringify(enumerate(m, floor, 0, 1)));
