// Standalone arithmetic regression, not proof by finite sampling.
function run(){
 const ok=b=>{if(!b)throw Error("regression failure")};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const pow2=k=>1n<<BigInt(k);
 const factors=n=>{let z=[];for(let p=2;p<=n;p++)while(n%p===0){n/=p;z.push(p)}return z};
 const packet=(m,p)=>{let A=pow2(m),S=0n;for(let i=0;i<p;i++)S=A*S+(i%2?-1n:1n);let d=BigInt(p),ep=S%d===0n?1:0;ok(ep===Number((A+1n)%d===0n));if(ep)ok(S%(d*d)!==0n);return [ep?S/d:S,ep]};
 const lower=(m,p,P)=>{let L=1n,h=0;while(L<P){L*=2n;h++}let j=0;while(pow2(j+1)<=BigInt(p))j++;ok(P>1n&&L/2n<P&&P<L&&h===m*(p-1)-j);ok(L*pow2(m)>P*(pow2(m)+1n));ok(L*pow2(j)>P*BigInt(p))};
 const c={};const add=(k,n=1)=>c[k]=(c[k]||0)+n;
 for(let m=1;m<=18;m++)for(let t=3;t<=101;t+=2){let p=factors(t).at(-1),[P,ep]=packet(m,p),T=pow2(m*t)+1n;ok(T%P===0n&&gcd(P,T/P)===1n&&gcd(P,pow2(m)+1n)===1n);add('largest_packet');if(ep&&m>=2){lower(m,p,P);add('stripped_lower')}}
 for(let a=2;a<=1200;a++){let b=1;while(a%(2*b)===0)b*=2;let m=b,Ps=[],prod=pow2(b)+1n,T=pow2(a)+1n;for(let p of factors(a/b).reverse()){let [P,ep]=packet(m,p);ok(ep===Number((pow2(b)+1n)%BigInt(p)===0n));ok(T%P===0n&&gcd(P,T/P)===1n);if(ep&&m>=2){lower(m,p,P);add('chain_lower')}for(let Q of Ps){ok(gcd(P,Q)===1n);add('pair_checks')}Ps.push(P);prod*=P*(ep?BigInt(p):1n);m*=p;add('chain_packet')}ok(m===a&&prod===T);add('exponents')}
 for(let p=3;p<300;p+=2){let J=0;while(pow2(J+1)<=BigInt(p))J++;let r=pow2(J);ok(BigInt(p)**r>2n*pow2(J*Number(r)));add('weight_integer_bound')}
 ok(3n**25n<10n**12n&&10n**12n<3n**26n);
 return JSON.stringify(Object.fromEntries(Object.entries(c).sort()));
}
console.log(run());
