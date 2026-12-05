// Independent exact BigInt arithmetic controls. NOT a proof by testing.
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const val=(n,p)=>{let v=0n;while(n%p===0n){n/=p;v++}return v};
const strip=(n,p)=>{while(n%p===0n)n/=p;return n};
function ck(x){if(!x)throw Error('audit failure')}
let o={atom_cases:0,gcd_cases:0,hub_cases:0,known_balance_controls:0,square_growth_cases:0,sunflower_pair_cases:0};
for(const b of [2n,5n])for(let n=1n;n<=80n;n++)for(let m=1n;m<=80n;m++){
 const g=gcd(m,n); const E=(m/g%2n===1n&&n/g%2n===1n)?b**g+1n:(b%2n===0n?1n:2n);
 ck(gcd(b**m+1n,b**n+1n)===E);o.gcd_cases++;
}
for(let d=1n;d<=1200n;d++){
 const n=2n**d+1n,w=strip(n,5n),q=n/w;
 ck(q===(d%4n===2n?5n**(1n+val(d/2n,5n)):1n));
 ck(q<=5n*d&&n<=5n*d*w&&(5n**d+1n)%4n===2n);o.hub_cases++;
 if(d>=4n){ck(d*d<=2n**d&&d<5n*w);o.square_growth_cases++}
}
// Independent atom representation by divisibility of all odd prime powers <=150.
let powers=[];for(let q=3;q<=149;q+=2){let prime=true;for(let d=2;d*d<=q;d++)if(q%d===0){prime=false;break}if(prime){for(let w=q;w<=150;w*=q)powers.push([q,w]);}}
for(let m=1;m<=150;m+=2)for(let n=1;n<=150;n+=2){let v=1n;for(const [q,w] of powers)if(m%w===0&&n%w===0)v*=BigInt(q);ck(v===gcd(BigInt(m),BigInt(n)));o.atom_cases++}
for(const g of [1n,2n,3n,4n,6n,8n,9n,10n,12n,18n]){
 const ps=[3n,5n,7n,11n,13n].filter(p=>g%p!==0n);
 for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++)for(const x of [1n,2n])for(const y of [1n,2n]){
 const m=g*ps[i]**x,n=g*ps[j]**y;ck(gcd(m,n)===g);
 for(const [b,h] of [[2n,5n],[5n,2n]]){ck(gcd(strip(b**m+1n,h),strip(b**n+1n,h))===strip(b**g+1n,h));o.sunflower_pair_cases++}
 }
}
const product=xs=>xs.reduce((a,b)=>a*b,1n);
for(const [a,e,P] of [[2n,1n,[3n]],[6n,1n,[3n,7n,13n]],[18n,4n,[3n,7n,11n,13n,19n,37n,79n,109n,157n,313n]]]){
 ck((2n**a+1n)*(5n**e+1n)*product(P.map(p=>p+1n))===2n**(a+1n)*5n**e*product(P));o.known_balance_controls++;
}
console.log(JSON.stringify(o,null,2));
