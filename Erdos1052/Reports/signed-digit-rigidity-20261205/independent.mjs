// Independent BigInt arithmetic: digit division, table dynamic program, string transitions.
function w(x,b){
  if(x<0n)x=-x;let cost=0;
  while(x){let r=x%b;
    if(b===2n){if(r===1n && x%4n===3n)r=-1n;}
    else if(r>2n)r-=b;
    cost+=Number(r<0n?-r:r);x=(x-r)/b;
  }return cost;
}
function table(base){let dp=[0,1];for(let n=2;n<=10000;n++){
  let m=Infinity;for(let r=1-base;r<base;r++)if((n-r)%base===0){let t=Math.abs((n-r)/base);if(t<n)m=Math.min(m,Math.abs(r)+dp[t]);}
  dp[n]=m;if(w(BigInt(n),BigInt(base))!==m)throw Error('optimal weight');
}return dp.length;}
const out={optimal_2:table(2),optimal_5:table(5)};
let cnt=0;
for(const [c,step,k] of [[1n,2n,1],[2n,10n,3]])for(let r=1n;r<=201n;r+=2n){let n=2n**(step*r)+1n,d=5n**c;if(n%d||w(n/d,2n)!==k*Number(r))throw Error('source');cnt++;}
out.five_power_sources=cnt;cnt=0;
for(let m=1n;m<=32n;m++)for(let r=3n;r<=101n;r+=2n){
  for(const b of [2n,5n]){let n=b**(m*r)+1n,d=b**m+1n;let k=Number(b===2n&&m===1n?(r+1n)/2n:r);if(n%d||w(n/d,b)!==k)throw Error('quotient');}cnt++;
}out.odd_quotients_each_base=cnt;
for(let e=1n;e<=1000n;e++)if(w((5n**e+1n)/2n,5n)!==Number(2n*e+1n))throw Error('five');out.five_sources=1000;
function trans(x,k){let M=1n<<BigInt(k);x=((x%M)+M)%M;let s=x.toString(2).padStart(k,'0'),t=0;for(let i=0;i<k;i++)if(s[i]!==s[(i+1)%k])t++;return t;}
cnt=0;for(let k=1;k<10;k++)for(let n=0n;n<2n**BigInt(k);n++)for(let i=0;i<k;i++)for(const z of [-1n,1n]){if(Math.abs(trans(n+z*(1n<<BigInt(i)),k)-trans(n,k))>2)throw Error('transition');cnt++;}out.cyclic_transitions=cnt;
cnt=0;let run=0;
for(let D=3n;D<130n;D+=2n){let B=D.toString(2).length-1;let rem=1n,prev=-1n,len=0;
  for(let n=1;n<=128;n++){rem*=2n;let digit=rem/D;rem%=D;len=digit===prev?len+1:1;prev=digit;if(len>B)throw Error('run');run++;
    const a=2n**BigInt(n)+1n;if(a%D===0n){if(n>B*(2*w(a/D,2n)+3))throw Error('general divisor');cnt++;}
  }
}out.rational_digit_runs=run;out.rational_divisors=cnt;
// Signed dyadic-floor term count. No floating point; use an explicit denominator.
let s=1234567n;function rnd(n){s=(1103515245n*s+12345n)%2147483648n;return Number(s%BigInt(n));}
for(let j=0;j<5000;j++){let den=1n<<20n,x=0n,T=1+rnd(40);for(let i=0;i<T;i++){let k=rnd(41);x+=(rnd(2)?1n:-1n)*(1n<<BigInt(k));}let f=x>=0n?x/den:-((-x+den-1n)/den);if(w(f,2n)>T)throw Error('floor');}out.dyadic_floor_terms=5000;
console.log(JSON.stringify(Object.fromEntries(Object.entries(out).sort()),null,2));
