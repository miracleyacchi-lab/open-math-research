function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function primeFactors(n){let out=[];for(let p=3;p<=n;p+=2)while(n%p===0){out.push(p);n/=p}return out}
const P=e=>1n<<BigInt(e), assert=b=>{if(!b)throw Error('failed')};let n1=0,n2=0,n3=0,n4=0;
function packet(m,r){let b=P(m)+1n,q=(P(m*r)+1n)/b,c=b%BigInt(r)===0n?BigInt(r):1n;assert(q%c===0n);return q/c}
for(let t=3;t<=101;t+=2){let r=primeFactors(t).at(-1);for(let m=2;m<=12;m++){let A=packet(m,r),W=P(m*t)+1n;assert(A>1n&&W%A===0n&&gcd(A,W/A)===1n);n1++}}
for(let G of [1,2,4,8,16])for(let d=1;d<=101;d+=2){let W=P(G*d)+1n,m=G;for(let r of primeFactors(d).reverse()){let A=packet(m,r),s=BigInt(r);assert(((P(m)+1n)%s===0n)===((P(G)+1n)%s===0n));assert(W%A===0n&&gcd(A,W/A)===1n);m*=r;n2++}assert(m===G*d)}
for(let m=2;m<=12;m++){let b=P(m);for(let k=0;k<=m+2;k++){let c=P(k);for(let r=3n;r<=b+1n;r+=2n){if(r*b>(b-1n)*c)assert(r*b>=(b+1n)*c);n3++}}}
for(let u=2;u<=8;u++){let Q=(P(3**u)+1n)/3n,r=3n**BigInt(u);assert(Q%r===0n&&Q%(3n*r)!==0n&&Q%19n===0n&&Q%361n!==0n);n4++}
console.log(n1,n2,n3,n4,'PASS');
