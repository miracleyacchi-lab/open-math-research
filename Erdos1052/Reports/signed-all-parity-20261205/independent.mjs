import assert from 'node:assert/strict';
const pow=(b,e)=>b**BigInt(e), two=e=>pow(2n,e), five=e=>pow(5n,e);
const abs=x=>x<0n?-x:x;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
// Fixed-point intervals: at most one scaled unit rounding per term,
// plus at most one unit for the entire rigorously bounded positive tail.
const scale=two(192),N=220;
function logBounds(a,b){
  let l=0n;
  for(let i=0;i<N;i++){
    const k=2*i+1;
    l+=2n*scale*pow(a,k)/(pow(b,k)*BigInt(k));
  }
  const k=2*N+1;
  assert(2n*scale*pow(a,k)*b*b < pow(b,k)*BigInt(k)*(b*b-a*a));
  return [l,l+BigInt(N)+1n];
}
const [l2,u2]=logBounds(1n,3n),[l54,u54]=logBounds(1n,9n);
const p=6486051309356164n,q=2793390253400937n;
assert(gcd(p,q)===1n && q>two(40) && q<two(52));
assert(2n*l2>scale);
for(const [n,d] of [[l54,u2],[u54,l2]]){
  assert(abs((2n*q-p)*d+q*n)*two(42)<d);
}
let allZ=0,eligible=0,chain=0,bridge=0,norm=0,book=0;
for(let m=6;m<=54;m++){
  const s=2*m+1, A=two(s)-two(m+1)+1n;
  for(let w=1;w<=m;w++)for(let z=1;z<=s;z++){
    const v=five(w),b=two(z); allZ++;
    if(v<b && 2n*v>b){
      eligible++;
      assert(v*two(s)<=A*b);
    }
  }
}
for(let m=3;m<=400;m++){
  const t=two(m),A=2n*t*(t-1n)+1n;
  if(A%5n===0n)continue;
  chain++;
  let witness=false;
  if((t*t-t+1n)%3n===0n && t*t-t+1n>3n)witness=true;
  if(m%5===0){const y=two(m/5),d=y*y-y+1n; if(d>1n&&d<t*t-t+1n&&(t*t-t+1n)%d===0n)witness=true;}
  for(let j=0;j<Math.min(m,10);j++){
    const v=two(m-j)*(t-1n)+1n;
    if(v>11n&&v%11n===0n)witness=true;
  }
  assert(witness);
}
for(let a=6;a<=200;a+=2){
  const A=two(a),r=two(a/2);
  assert(A/2n+r+1n<A);
  assert(2n*A-2n*r+1n>A+1n);
  assert(4n*A*(A+1n)<5n*A*A);
  // z/2 +13z^2/8 < z, z=1/r
  assert(4n*r+13n<8n*r);
  bridge++;
}
for(let m=6;m<=300;m++){
  const s=2*m+1,A=two(s),B=two(m+1);
  assert((A+B+1n)*(A-B+1n)===two(2*s)+1n);
  assert(64n*(A-B+1n)>63n*A);
  norm++;
}
for(let c=1;c<=8;c++)for(let cp=1;cp<=c;cp++)for(let x=0;x<=cp;x++)for(let y=0;y<=c-cp;y++){
  assert(five(x+y)*7n*13n*five(c-x-y)*19n===five(c)*7n*13n*19n);
  book++;
}
assert(313n*64n<2n*160n*63n);
assert(314n*158n*80n===320n*157n*79n);
console.log(JSON.stringify({logCertificate:true,allZ,finiteCases:eligible,chainCases:chain,bridgeCases:bridge,normalizations:norm,chargeBookkeeping:book}));
