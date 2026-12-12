const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const check=(p,msg)=>{if(!p)throw Error(msg)};
const chi=t=>t%8===1||t%8===7?1:-1;
const pow=(b,e)=>b**BigInt(e);
const A=(k,s)=>pow(2n,k)+BigInt(s)*pow(2n,(k+1)/2)+1n;
const val=(n,p)=>{let v=0;while(n%p===0n){n/=p;v++}return v};
const totient=d=>{let s=0;for(let i=1;i<=d;i++)if(gcd(BigInt(d),BigInt(i))===1n)s++;return s};
const factors=d=>{let f=[];for(let p=3;p<=d;p+=2){if(d%p===0){f.push(p);while(d%p===0)d/=p}}return f};
const signed=new Map(),qs=new Map();let n=0,transport=0,norm=0,leaf=0;
for(let k=1;k<52;k+=2)for(let t=1;t<32;t+=2)for(let s of [-1,1]){check(A(k*t,s*chi(t))%A(k,s)===0n,'transport');transport++}
for(let d=1;d<=1501;d+=2){let x=A(d,1),y=A(d,-1),q=pow(4n,d)+1n;for(let k=1;k<d;k+=2)if(d%k===0){let b=signed.get(k);let s=chi(d/k);check(x%b[s===1?0:1]===0n&&y%b[s===1?1:0]===0n,'signed divisor');x/=b[s===1?0:1];y/=b[s===1?1:0];check(q%qs.get(k)===0n,'unsigned divisor');q/=qs.get(k)}signed.set(d,[x,y]);qs.set(d,q);let ph=totient(d),P=pow(2n,ph);check(x*y===q&&gcd(x,y)===1n,'product');check(10n*x>=P&&10n*y>=P,'size');let fs=factors(d),c=d/fs.reduce((a,b)=>a*b,1);check(val(q,5n)===(d===1||fs.length===1&&fs[0]===5?1:0),'5 valuation');if(d>=7){check(x>5n&&y>5n,'leaf');leaf++}if(c>1&&fs.length%2===1){check((x>P||y>P)&&2n*x>P&&2n*y>P&&q<P*P,'odd signed');norm++}if(d===1||d===3||d===5){let a=d===1?[1n,5n]:d===3?[1n,13n]:[5n,41n];check((x===a[0]&&y===a[1])||(y===a[0]&&x===a[1]),'small')}n++}
const rat=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return[a/g,b/g]};const mul=(...rs)=>rs.reduce((a,b)=>rat(a[0]*b[0],a[1]*b[1]),rat(1));const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];const U=p=>rat(p+1,p-1);
let E7=mul(rat(8,7),rat(14,13),rat(104,103),U(823)),E31=mul(rat(32,31),rat(62,61),U(487)),E127=mul(rat(128,127),U(1015)),E3=mul(rat(4,3),rat(12,11),rat(44,43),U(343));
for(let z of [mul(rat(8,7),U(55)),mul(rat(8,7),rat(14,13),U(415))])check(!lt(E7,z),'E7');check(!lt(E31,mul(rat(32,31),U(247))),'E31');for(let z of [mul(rat(4,3),U(23)),mul(rat(4,3),rat(12,11),U(109))])check(!lt(E3,z),'E3');let cap3=mul(E7,E31,E127,rat(3072,3071)),cap57=mul(E3,E31,E127,rat(3072,3071));check(lt(cap3,rat(4,3))&&lt(cap57,rat(8,5))&&lt(rat(12,11),rat(23,18))&&lt(rat(12,11),rat(59,48))&&lt(cap3,rat(23,16)),'caps');let fmt=z=>z.map(String).join('/');console.log('signed_transport='+transport+' signed_packets='+n+' non_squarefree_odd_support='+norm+' two_ordinary_halves='+leaf+'\ncaps='+fmt(cap3)+','+fmt(cap57)+'; leaf_caps='+fmt(E3)+','+fmt(E7)+','+fmt(E31)+','+fmt(E127));
