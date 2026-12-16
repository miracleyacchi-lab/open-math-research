const gcd=(a,b)=>b?gcd(b,a%b):a;
const rat=(a,b=1n)=>{const g=gcd(a<0n?-a:a,b);return [a/g,b/g]};
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
const hi=rat(16n*5n**7n+60n,15n*5n**7n),lo=rat(16n*5n**7n-60n,15n*5n**7n);
let states=0,hits=0,max=0n;
function rec(seq,roots,b,F){
 states++;if(cmp(F,hi)>0n)return;if(cmp(F,lo)>=0n){hits++;return;}if(!b)return;
 const gap=sub(lo,F),B=2n*BigInt(b)*gap[1]/gap[0];if(B>max)max=B;
 for(let mask=0;mask<(1<<roots.length);mask++){
  let c=1n,remain=[];roots.forEach((p,j)=>{if(mask&(1<<j))c*=p;else remain.push(p)});
  for(let h=1;h<=b;h++)for(let u=(1n<<BigInt(h))*c;u<=B+1n;u*=5n){
   let p=u-1n;if(p<7n||p<=(seq.at(-1)??1n)||p%3n!==1n||p%5n===0n||seq.some(z=>gcd(p,z)!==1n))continue;
   rec([...seq,p],[...remain,p],b-h,mul(F,rat(p+1n,p)));
  }
 }
}
rec([],[],5,rat(1n));if(states!==13||hits!==0||max!==429n)throw Error('unexpected certificate');
console.log(`r 7 states ${states} maxbound ${max} survivors ${hits}`);
function assertLT(x,y){if(cmp(x,y)>=0n)throw Error('inequality');}
const F=(...a)=>a.reduce((z,p)=>mul(z,rat(BigInt(p+1),BigInt(p))),rat(1n));
assertLT(mul(F(7),rat(5n,4n)),rat(8n,5n));assertLT(mul(F(19,19,19),rat(5n,4n)),rat(8n,5n));
for(let a of [[3,7],[7,7,7]])assertLT(mul(F(...a),rat(25n,24n)),rat(8n,5n));
for(let a of [[7,13,37],[7,19,23],[19,23,29,31,37]])assertLT(mul(F(...a),rat(125n,124n)),rat(32n,25n));
for(let a of [[19,31,31,31],[31,31,31,31,31]])assertLT(mul(F(...a),rat(25n,24n)),rat(32n,25n));
console.log('9 exact numerical inequalities passed');
