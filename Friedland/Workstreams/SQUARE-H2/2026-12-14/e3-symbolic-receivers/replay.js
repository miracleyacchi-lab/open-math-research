// Compact arithmetic replay; NOT the independently executed actual-arm regression.
const cd=(n,d)=>(n+d-1n)/d;
function check(a,m){
 const h=(a+1n)/2n,q=(m-h)/2n,r=cd(a*m*m,a+2n*m-2n),k=r-a*q,d=4n*k-3n*a,N=a*h*h-k*(a+2n*h-2n),y=h*h-k;
 if(m<h || (m-h)%2n || d<1n || 5n*d>a || q*d<N || q<y || r*(a+2n*m-2n)-a*m*m!==q*d-N)throw Error('gate '+a+' '+m);
}
let tests=0;
for(let a=9n;a<=10001n;a+=2n){
 const h=(a+1n)/2n,D=4n*(4n*a/5n)-3n*a;
 if(D<=0n){if(a!==11n)throw Error('exception');continue;}
 let m=cd(cd(a*(a-2n)**2n,D)-a+2n,2n);if(m<a)m=a;if((m-h)%2n)m++;
 for(const j of [0n,2n,10n,10000n]){check(a,m+j);tests++;}
}
console.log('threshold tests',tests);
