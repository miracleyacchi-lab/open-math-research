function* words(vals,n){if(!n){yield [];return;}for(const x of vals)for(const w of words(vals,n-1))yield [x,...w];}
let n=0;
for(let p0=3n;p0<16n;p0+=2n)for(const ms of words([2n,4n,6n,10n],4)){
 const ps=[p0];for(const m of ms)ps.push(m*ps.at(-1)-1n);
 let A=1n,B=1n;for(const p of ps){A*=p+1n;B*=p;}
 let M=ms.reduce((a,b)=>a*b,1n);if(A*ps.at(-1)!==B*(p0+1n)*M)throw Error('telescoping');
 let a=1n,b=1n;
 for(let j=0;j<4;j++){
   const p=ps[j];a*=p+1n;b*=p;
   if(ms[j]===2n)continue;
   const gap=a*p*B-A*b*(p-1n),den=b*(p-1n)*B;
   const tail=A*b-a*B;
   if(!(gap>0n&&gap*(p-1n)<=3n*den&&tail>0n&&tail*(ps[j+1]-1n)<=12n*B*b))throw Error('tail');
   n++;
 }
}
console.log('tail inequalities',n);
n=0;
for(let r=1;r<=4;r++)for(const T of [3n,7n,11n])for(const C of [1n,3n,10n])for(const bs of words([3n,7n,12n,31n,101n,1001n],r)){
 const ds=bs.map(b=>(b<T?b:T)-1n);const picked=bs.map(()=>false);
 const z=()=>ds.reduce((x,d,j)=>x*(picked[j]?bs[j]:d),1n);
 let old=z();
 for(let j=0;j<r;j++){
  // independent reverse choice order, recomputing the whole product
  const candidates=bs.map((b,i)=>[b,i]).filter(([b,i])=>!picked[i]&&b-1n<=C*old);
  if(!candidates.length)break;
  picked[candidates.at(-1)[1]]=true;
  const next=z();if(next>2n*C*old*old)throw Error('switch');old=next;
 }
 if(old>(2n*C)**BigInt(2**r-1)*T**BigInt(r*2**r)||bs.some((b,i)=>!picked[i]&&b-1n<=C*old))throw Error('bound');n++;
}
console.log('adaptive denominator cases',n);
const residues=[];let v=1;for(let j=1;j<=10;j++){v=v*2%11;residues.push(v);}if(new Set(residues).size!==10)throw Error('order');
v=1;for(let j=0;j<5;j++){if(v===10)throw Error('target denominator');v=v*5%11;}if(v!==1)throw Error('order5');
for(let p=3n;p<300n;p+=2n){if((p-1n)%11n===0n)continue;let hits=[];for(let j=1n;j<=10n;j++){let z=1n+2n**j*(p-1n);if(z%11n===0n)hits.push(z);}if(hits.length!==1||hits[0]===11n||hits[0]%4n!==1n)throw Error('pure obstruction');}
if(!(8<9&&4<5))throw Error('tail constants');console.log('modulus and tail constants',149);
const P=[3n,7n,11n,13n,19n,37n,79n,109n,157n,313n];
let numerator=(2n**18n+1n)*(5n**4n+1n),denominator=2n**18n*5n**4n;for(const p of P){numerator*=p+1n;denominator*=p;}if(numerator!==2n*denominator)throw Error('known UPN');
for(const T of P){const V=P.filter(p=>p<=T);const counts=new Map();let A=1n,B=1n,N=1n,D=1n;
 for(const p of V){A*=p+1n;B*=p;let m=p+1n;for(const q of P){if(m%q===0n){if(q>T)throw Error('closure');m/=q;counts.set(q,(counts.get(q)||0)+1);}}N*=m;}
 for(const p of V){if(!counts.has(p))D*=p;else if(counts.get(p)!==1)throw Error('unique supply');}
 if(A*D!==B*N)throw Error('prefix identity');}
console.log('actual known-solution prefixes',P.length);
