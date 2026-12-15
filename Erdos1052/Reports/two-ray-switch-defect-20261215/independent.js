let count=0;
const s=[2n,4n,10n,20n,50n];
function gcd(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a;}
for(const A of [1n,2n,5n])for(const D of [1n,3n,7n])for(const p of [7n,11n])for(const q of [13n,19n])for(const M of [1n,2n,10n])for(const N of [1n,4n,5n])for(const m of s)for(const n of s){
 const a=D*p*q-A*M*N,b=m*a-D*q,P=m*p-1n,c=n*b-D*P;
 if(c!==D*P*(n*q-1n)-A*M*N*m*n)throw Error('update');
 if((m*a-b)*(n*b-c)!==D*(A*M*N*m+b))throw Error('switch');
 const d=n*b-D*q;if(m*a-n*b!==b-d)throw Error('repeat');
 if(gcd(A*M*N,D)===1n&&gcd(a,D)!==1n)throw Error('gcd');
 count++;
}
console.log('ARITHMETIC_CASES',count);
