const assert=(x)=>{if(!x)throw Error('assertion failed')};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const pow=(a,b,p)=>{let r=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)r=r*a%p;return r};
const prime=p=>{if(p<2n)return false;if(p%2n===0n)return p===2n;for(let i=3n;i*i<=p;i+=2n)if(p%i===0n)return false;return true};
const D=[5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38].map(BigInt);
let M=1n;for(const v of [6n,8n,...D.map(x=>2n*x),11497n,18013n,11071n])M=M/gcd(M,v)*v;
const rows=[[5,0,23,47],[5,1,43,173],[5,2,107,857],[2,0,41,83],[2,0,53,107],[2,1,67,269],[2,1,73,293],[2,2,61,977],[2,2,151,2417],[2,3,113,3617],[2,3,191,6113],[2,4,109,6977],[2,4,229,14657],[2,20,163,683671553],[2,20,223,935329793],[2,24,307,20602421249],[2,24,379,25434259457],[2,33,59,2027224563713],[2,33,179,6150393167873]];
for(const row of rows){const [q,t,d,p]=row.map(BigInt);assert(prime(p)&&p%3n===2n&&p>5n&&gcd(d,M)===1n&&d%2n===1n);assert(pow(q,(1n<<t)*d,p)===p-1n);if(q===2n&&t>=2n)assert(pow(2n,1n<<t,p)!==p-1n);M*=d;}
const P=[3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,997,1249,1279,1459,1999,2539,2557,4999,5077,5113,5119,8191,9739,15991,16381,19477,20479,24979].map(BigInt);
for(const Q of [P,P.filter(p=>p!==24979n)]){const c=new Set();let A=1n,B=1n;for(const p of Q){assert(prime(p)&&p!==5n&&(p===3n||p%3n===1n));A*=p+1n;B*=p;let v=p+1n;for(let r=2n;r<=v;r++){while(v%r===0n){v/=r;if(r!==2n&&r!==5n){assert(Q.includes(r)&&!c.has(r));c.add(r);}}}}assert(!c.has(3n)&&!c.has(313n)&&c.has(157n));if(Q.length===P.length)assert(A>2n*B&&1000000n*A<2000001n*B);else{assert(10000n*A>19999n*B&&A<2n*B);assert(30000n*(2n*B-A)<2n*A);} }
console.log('19 modular witnesses, 2 relaxed prefixes: PASS');
