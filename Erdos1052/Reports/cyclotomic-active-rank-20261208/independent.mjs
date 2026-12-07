function independent(){
 const abs=x=>x<0n?-x:x, ok=(v,m)=>{if(!v)throw Error(m)},prod=xs=>xs.reduce((z,x)=>z*x,1n);
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function rat(n,d=1n){if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]}
 function add(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
 function mul(a,b){return rat(a[0]*b[0],a[1]*b[1])}
 function le(a,b){return a[0]*b[1]<=b[0]*a[1]}
 function ceilSqrt(x){let lo=0n,hi=1n;while(hi*hi<x)hi*=2n;while(hi-lo>1n){let m=(lo+hi)/2n;if(m*m>=x)hi=m;else lo=m}return hi}
 function prime(n){if(n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true}
 let seed=123128n;const rand=n=>{seed=(seed*48271n)%2147483647n;return Number(seed%BigInt(n))};
 let count={primeSets:0,divisorSums:0,selectiveSums:0,smallReciprocalTriggers:0,thresholdBounds:0,commonScaleColumns:0,rootWitnesses:0,oppositeBinomialChecks:0};
 for(let t=0;t<2200;t++){
  let r=t%5,A=ceilSqrt(BigInt(r+1)**BigInt(r+1)),s=1+rand(8),b=BigInt(1+rand(8)),qs=[],start=t%2===0?Number(32n*A*BigInt(s))+10:3;
  while(qs.length<s){let q=start+rand(700);while(!prime(q))q++;if(!qs.includes(q))qs.push(q)}
  let R=prod(qs.map(BigInt)),n=b*R,m=1n<<BigInt(s),eta=add(qs.reduce((z,q)=>mul(z,rat(BigInt(q+1),BigInt(q))),rat(1n)),rat(-1n)),recip=qs.reduce((z,q)=>add(z,rat(1n,BigInt(q))),rat(0n));
  let divs=[1n];for(let q of qs)divs=divs.concat(divs.map(d=>d*BigInt(q)));let frozen=divs.slice(1).reduce((z,d)=>z+n/d,0n);
  ok(rat(frozen,n)[0]===eta[0]&&rat(frozen,n)[1]===eta[1],"divisor sum");count.divisorSums++;
  let active=qs.filter(()=>rand(2)===0),core=prod(active.map(BigInt)),selective=divs.filter(d=>core%d!==0n).reduce((z,d)=>z+n/d,0n),pall=qs.reduce((z,q)=>mul(z,rat(BigInt(q+1),BigInt(q))),rat(1n)),pcore=active.reduce((z,q)=>mul(z,rat(BigInt(q+1),BigInt(q))),rat(1n));
  ok(le(rat(selective,n),add(pall,rat(-pcore[0],pcore[1])))&&le(add(pall,rat(-pcore[0],pcore[1])),rat(selective,n)),"selective divisor sum");count.selectiveSums++;
  if(le(recip,rat(1n,16n*A))){ok(8n*A*frozen<=n,"frozen threshold");ok(8n*A*m<=n,"factor-count threshold");ok(4n*A*(frozen+m)<=n,"combined threshold");count.smallReciprocalTriggers++;count.thresholdBounds+=3}
  count.primeSets++;
 }
 // Independent exact witness test: represent radius by rational signed exponent -e/s.
 // The factor with globally largest absolute slope has a primitive 2|s|-th argument.
 for(let t=0;t<10000;t++){
  let N=2+rand(8),src=Array.from({length:N},(_,i)=>({e:BigInt(i+1),d:BigInt(rand(31)-15),sign:rand(2)?1:-1})),a=src.filter(x=>x.d!==0n);if(!a.length)continue;
  let v=a.reduce((p,q)=>abs(q.d)>abs(p.d)?q:p),k=abs(v.d);
  for(let w of a)if(w.sign!==v.sign){let circle=w.e*v.d===v.e*w.d,angle=abs(w.d)%k===0n&&(abs(w.d)/k)%2n===1n;ok(!(circle&&angle),"unmatched root");count.oppositeBinomialChecks++}
  count.rootWitnesses++;
 }
 return {count,scope:"Exact independent arithmetic of reciprocal thresholds and primitive-angle witnesses; not actual H2 endpoints."};
}
console.log(JSON.stringify(independent(),null,2));
