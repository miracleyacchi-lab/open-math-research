// Independent BigInt and recursive combinatorial replay of the arithmetic.
// All tested objects are arithmetic controls; they need not be actual H2 balances.
const counts = {};
function hit(k) {counts[k]=(counts[k]||0)+1;}
function check(b) {if (!b) throw new Error('assertion failed');}
const two=n=>2n**BigInt(n);
const source=(s,sign)=>two(s)+BigInt(sign)*two((s+1)/2)+1n;
for (let s=3;s<=81;s+=2) {
  for (let r=3;r<=61;r+=2) {
    let t=s*r;
    let nums=[];
    for (const eps of [-1,1]) {
      let a=source(s,eps), plus=source(t,1), minus=source(t,-1);
      // Do not use the sign-transport formula to select the quotient.
      check(Number(plus%a===0n)+Number(minus%a===0n)===1);
      let chosen=plus%a===0n?1:-1;
      let eta=[1,7].includes(r%8)?eps:-eps;
      check(chosen===eta);
      let q=source(t,chosen)/a;
      check(eps===-1?q>two(t-s):2n*q>two(t-s));
      nums.push(q); hit('signed_quotient');
    }
    check(nums[0]*nums[1]*(two(2*s)+1n)===two(2*t)+1n);
    hit('signed_product');
  }
}
for(let a=3;a<1000;a+=2) {
  // (1-x+x^2)<(1-2x/3) after multiplication by 3(2^a)^2.
  let d=two(a); check(3n*(d*d-d+1n)<3n*d*d-2n*d);
  hit('odd_leaf_gap');
}
function primes(n){let p=[];for(let k=2;k<n;k++)if(!p.some(q=>k%q===0))p.push(k);return p;}
for(let k=3;k<=40;k++) {
  let b=two(k);
  const bad=m=>m%3n===2n||m%5n===4n||m%10n===6n;
  check(bad(b));
  for(const q of primes(200).filter(p=>p>=5)) {
    let m=b, prev=false;
    for(let j=0;j<=22;j++) {
      let forced=bad(m);
      let parity=k%2===0&&q===5?1:0;
      if(j%2===parity)check(forced);
      if(j>0)check(prev||forced);
      prev=forced;m*=BigInt(q);hit('layer_residue');
    }
    hit('consecutive_layer_cover');
  }
  let m=b;
  for(let j=1;j<=22;j++){
    m*=3n; check(m>=24n&&m%5n!==0n);
    let c=two(Number(m%10n))-1n;
    check(Array.from({length:10},(_,i)=>i+1).some(l=>(1n+two(l)*c)%11n===0n));
    hit('tripling_mod11');
  }
}
// Encode every divisor by its actual ordinary integer, independently of tuple-set keys.
const bases=[3,5,7,11];
function enumerate(v){
  const ret=[];
  function visit(i,n,w,sf){
    if(i===v.length){if(w%2===0||sf)ret.push(n);return;}
    let m=1;
    for(let j=0;j<=v[i];j++) {visit(i+1,n*m,w+Number(j>0),sf&&j<=1);m*=bases[i];}
  }
  visit(0,1,0,true);return ret;
}
function cart(v){let out=[];for(let i=0;i<256;i++){let w=[i&3,(i>>2)&3,(i>>4)&3,(i>>6)&3];if(w.every((j,k)=>j>=v[k]))out.push(w);}return out;}
function C(v){let plus=1,minus=1,t=0;for(let j of v){plus*=j+1;minus*=1-j;t+=Number(j>0);}return (plus+minus)/2+(t?2**(t-1):0);}
const map=new Map(cart([0,0,0,0]).map(v=>[v.join(','),new Set(enumerate(v))]));
for(let v of cart([0,0,0,0])){
  let old=map.get(v.join(',')); check(old.size===C(v));hit('potential_formula');
  for(let w of cart(v)){
    let newer=map.get(w.join(','));check([...old].every(x=>newer.has(x)));
    let diff=[...newer].filter(x=>!old.has(x)).length;
    check(diff===C(w)-C(v));
    let t=v.filter(j=>j>0).length,tt=w.filter(j=>j>0).length;
    let proper=w.some((j,i)=>j>v[i]);
    if(tt>=2){
      let extra=w.reduce((s,j)=>s+Math.max(0,j-1),0)-v.reduce((s,j)=>s+Math.max(0,j-1),0);
      let lower=2**tt-2**t+2**(tt-2)*extra;
      check(diff>=lower); if(proper)check(lower>0);hit('transition_lower_bound');
    }
    if(proper&&!diff){check(t===1&&tt===1);hit('potential_equal_prime_power');}
    hit('divisor_set_inclusion');
  }
}
for(let [a,P] of [[2,[3n]],[6,[3n,7n,13n]]]){
  check((two(a)+1n)*6n*P.reduce((z,p)=>z*(p+1n),1n)===two(a+1)*5n*P.reduce((z,p)=>z*p,1n));hit('true_small_balance_outside_H2');
}
console.log(JSON.stringify(Object.fromEntries(Object.entries(counts).sort(([a],[b])=>a.localeCompare(b))),null,2));
