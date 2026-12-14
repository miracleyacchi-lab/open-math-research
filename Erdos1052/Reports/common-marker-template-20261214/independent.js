// Exact independent integer replay, no floating point approximations in comparisons.
const C={};const tick=k=>C[k]=(C[k]||0)+1;const check=(x,m='assert')=>{if(!x)throw Error(m)};
const pow=h=>1n<<BigInt(h);
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const rat=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>rat(a*d+b*c,b*d), neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>rat(a*c,b*d), eq=([a,b],[c,d])=>a*d===b*c, le=([a,b],[c,d])=>a*d<=b*c;
const comp=(s,k)=>new Set(Array.from({length:s.length-k+1},(_,i)=>s.slice(i,i+k))).size;
for(let H=1;H<10;H++)for(let mask=0;mask<2**H;mask++){
 const bits=mask.toString(2).padStart(H,'0'), A=BigInt(mask), val=rat(A,pow(H));
 for(const seed of [3n,5n,11n]){
  let a=1n,b=1n,last=seed,lastH=0;
  // At a marker the integer is constructed directly from the prefix, not by iterating multipliers.
  for(let h=0;h<=H;h++)if(h===0||bits[h-1]==='1'){
    let prefix=h?BigInt('0b'+bits.slice(0,h)):0n;
    let p=seed*pow(h)-prefix;a*=p+1n;b*=p;last=p;lastH=h;
  }
  check(eq(rat(last,pow(lastH)),sub(rat(seed),val)));
  check(a*(seed*pow(H)-A)===b*(seed+1n)*pow(H));tick('synthetic_telescopes');
 }
 for(let s=0;s<=H;s++){
  const k=H-s,tail=A&(pow(k)-1n),head=A>>BigInt(k);
  check((A-head*pow(k))===tail);
  const complement=pow(k)-1n-tail;
  check(tail+complement===pow(k)-1n);tick('shift_complement');
  for(let i=0;i<k;i++){
   const b=pow(k-i-1),edited=tail^b;check(edited-tail===((tail&b)?-b:b));tick('single_edits');
  }
 }
 for(let h=0;h<=H;h++)for(let k=1;k<=h;k++){check(comp(bits.slice(0,h),k)<=comp(bits,k));tick('complexity_truncation');}
}
for(const r of [3,5,7,11,13,17,19,23,29,31])for(let d=1;d<=4;d++)for(let word=0;word<4**d;word++){
 let m=1,c=0,w=word;
 for(let i=0;i<d;i++){const a=2**(1+w%4);w=Math.floor(w/4);m=m*a%r;c=((c*a-1)%r+r)%r;}
 let x=0;let steps=0;do{x=(m*x+c)%r;steps++}while(x!==0&&steps<r);
 check(x===0);tick('modular_returns');
}
const examples=[[1,[[3,1]]],[2,[[3,1],[5,1]]],[1,[[3,2],[5,1]]],[6,[[3,1],[5,1],[7,1],[13,1]]],[18,[[3,1],[5,4],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]]];
const isPrime=p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>=2};
const abundance=ts=>ts.reduce((f,t)=>mul(f,rat(t+1n,t)),rat(1));
for(const [a,fac] of examples){
 check(fac.every(([p])=>isPrime(p)));let ts=fac.map(([p,f])=>BigInt(p)**BigInt(f));let F=abundance(ts);check(eq(F,rat(pow(a+1),pow(a)+1n)));
 const P=fac.filter(x=>x[1]===1).map(x=>x[0]).sort((a,b)=>a-b), used=new Set();let J=P.length;
 // Each retained pure selected edge reduces the number of segments by one.
 for(const p of P){const ch=P.filter(q=>(p+1)%q===0);if(!ch.length)continue;const q=ch[0];check(!used.has(q));used.add(q);const m=(p+1)/q;if(m>=2&&(m&(m-1))===0)J--;}
 for(const B of [4,16,64,256,1024,4096,16384,65536,262144]){
  const FB=abundance(ts.filter(t=>t<=BigInt(B))), bound=add(rat(4*J,B),rat(6,Math.sqrt(B)));
  check(le(sub(F,FB),bound));if(pow(a)>=BigInt(B)){check(!le(rat(2),FB));check(le(sub(rat(2),FB),add(bound,rat(2,B))))};tick('actual_tail_snapshots');
 }
 tick('actual_upn');
}
for(const t of [1,9,25,27,49]){const f=t===1?rat(1):rat(t+1,t);check(!le(sub(rat(2),f),add(rat(2,64),rat(6,8))));tick('empty_snapshot_demo');}
console.log(JSON.stringify(Object.fromEntries(Object.entries(C).sort(([a],[b])=>a.localeCompare(b)))));
