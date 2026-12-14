const assert=require('assert');
const gcd=(a,b)=>b?gcd(b,a%b):a;
function choose(n,k){if(k>n)return 0n;let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}
function C(r,k){let s=0n;for(let t=0;t<=r;t++)s+=choose(k+r+1,t);return 4n*choose(k+r,r+1)+16n*s+2n*BigInt(r);}
let n=0,ns=0,nf=0;
for(let r=0;r<=6;r++)for(let k=1;k<=30;k++){
 let v=0n;for(let j=0;j<100;j++)v+=choose(k+j+r+1,r)<<(99n-BigInt(j));
 let t=0n;for(let i=0;i<=r;i++)t+=choose(k+r+1,i);let diff=(t<<100n)-v;
 assert(diff>0n&&diff*10n**12n<1n<<99n);n++;
}
// Generate smooth integers by multiplication with no exponent-tuple enumeration.
for(const R of [[],[3],[5],[3,5],[5,7,11]])for(let k=1;k<10;k++){
 const B=2**k;let v=[2];for(const q of [2,...R]){let a=[];for(const x of v)for(let y=x;y<=8*B;y*=q)a.push(y);v=a;}
 assert(new Set(v).size===v.length);assert(BigInt(v.filter(x=>x<=B).length)<=choose(k+R.length,R.length+1));
 for(let j=0;j<3;j++){assert(BigInt(v.filter(x=>x>B*2**j&&x<=B*2**(j+1)).length)<=choose(k+j+R.length+1,R.length));ns++;}
}
for(let k=1;k<=1000;k++){
 let d=BigInt(k)*(choose(k+1,2)+1n),m=2n*d+16n;
 assert(C(1,k)===2n*BigInt(k)**2n+18n*BigInt(k)+50n);
 let w=2n*m*m+18n*m+52n;assert(BigInt(w.toString(2).length)<=m-d);assert(m===BigInt(k)**3n+BigInt(k)**2n+2n*BigInt(k)+16n);
}
function frac(xs){let u=1n,v=1n;for(const x of xs){u*=x+1n;v*=x;}let g=gcd(u,v);return [u/g,v/g];}
const cases=[[1,[3n]],[2,[3n,5n]],[1,[9n,5n]],[6,[3n,5n,7n,13n]],[18,[3n,625n,7n,11n,13n,19n,37n,79n,109n,157n,313n]]];
for(const [a,odd] of cases){let [u,v]=frac(odd);assert(u*((1n<<BigInt(a))+1n)===2n*v*(1n<<BigInt(a)));let rep=odd.filter(x=>x===9n||x===625n);let r=rep.length;
 for(let k=1;k<20;k++){let B=1n<<BigInt(k);let xs=odd.filter(x=>x<=B),[s,t]=frac(xs);let P=xs.filter(x=>!rep.includes(x));let D=1n;for(const p of P)if(P.every(q=>(q+1n)%p!==0n))D*=p;for(const p of rep)if(p<=B)D*=p;
 assert(D%t===0n);assert(u*t>=s*v&&(u*t-s*v)*B<=C(r,k)*v*t);assert((2n*t-s)*D>=t);nf++;}
}
console.log('shell sums',n,'shell counts',ns,'gap',1000,'actual frontier cuts',nf,'PASS');
