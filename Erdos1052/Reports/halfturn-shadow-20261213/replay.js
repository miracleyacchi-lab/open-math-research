'use strict';
// Independent exact replay: ordinary doubling orbit, next forbidden prefix,
// scan T rather than invert j. No primality or H2-solution claim.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function inverse(a,m){let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error('not unit');return (x%m+m)%m}
function word(A){let x=A-2n, gap=0, h=0; do {x*=2n; if(x>A)x-=A;gap++;if(x%2n){if(gap%4!==1)return false;gap=0}h++;if(h>A)throw Error('orbit not closed')}while(x!==A-2n);return gap===0}
for(let w=1;w<=5;w++){
 const M=5**w,P=4*M/5;let arr=[],x=1;for(let i=0;i<P;i++){arr.push(x);x=2*x%M}
 if(x!==1||new Set(arr).size!==P)throw Error('order');
 const plus=Array(M).fill(0n),minus=Array(M).fill(0n);let last=-1;let cap=0n;
 for(let i=2*P-1;i>=0;i--){let z=arr[i%P];if(17*M<32*z&&32*z<24*M)last=i;
  if(i<P){if(last<i)throw Error('no hit');let y=arr[last%P],d=BigInt(last-i);plus[z]=(4n<<d)/BigInt(3*M-4*y);minus[z]=(32n<<d)/BigInt(32*y-17*M);if(plus[z]>cap)cap=plus[z];if(minus[z]>cap)cap=minus[z]}}
 let compatible=0,screened=0,survivors=[];
 for(let T=2*M+1;BigInt(T)<=cap;T+=2){if(gcd(T,M)!==1)continue;let t=BigInt(T),m=BigInt(M),inv=inverse(t,m);
  for(let s of [-1n,1n]){let j=Number(((-2n*s*inv)%m+m)%m);if(t>(s===1n?plus[j]:minus[j]))continue;compatible++;
   let A=t*m,B=1n;while((B<<1n)<A)B<<=1n;if(15n*A>=16n*B)continue;screened++;if(word(A))survivors.push([T,Number(A),j,Number(s)])}}
 console.log(JSON.stringify({w,M,cap:Number(cap),compatible,screened,survivors}));if(survivors.length)throw Error('survivor');
}
