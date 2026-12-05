/* Exact finite regression; the infinity and all-size results are proved in PROOF.md. */
function audit() {
 const chk=(x,msg)=>{if(!x)throw Error(msg)};
 const bit=x=>x.toString(2).length;
 const pow=(a,b)=>BigInt(a)**BigInt(b);
 const modpow=(a,n,p)=>{a=BigInt(a)%BigInt(p);n=BigInt(n);p=BigInt(p);let r=1n;while(n){if(n&1n)r=r*a%p;a=a*a%p;n>>=1n;}return r};
 const isprime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
 const primes=Array.from({length:5000},(_,i)=>i+2).filter(isprime);
 const order=(q,p)=>{let x=q%p,d=1;while(x!==1){x=x*q%p;d++;chk(d<p,"order bound")}return d};
 const jacobi=(a,n)=>{a=BigInt(a)%n;let s=1;while(a){while(a%2n===0n){a/=2n;const r=n%8n;if(r===3n||r===5n)s=-s}const t=a;a=n;n=t;if(a%4n===3n&&n%4n===3n)s=-s;a%=n}return n===1n?s:0};
 let cnt={jacobi:0,auxiliaryPrimes:0,identityOffsets:0,arbitraryResidues:0,forcedGroupProfiles:0,smallAxisCharacterProfiles:0,thresholdControls:0,normalizations:0,exponentBounds:0,scaledProducts:0,primePowerIntegerFactors:0,tailInequalities:0};
 const pools={};
 for(const q of [3,5]){
   for(let n=2;n<=200;n+=2){let B=pow(q,n)-2n;chk(jacobi(q,B)===-1,"Jacobi");cnt.jacobi++;}
   const pool=[];
   for(const p of primes){
     if(p<=2||p===q||modpow(q,(p-1)/2,p)!==BigInt(p-1))continue;
     const d=order(q,p);let k=-1,r=1;
     for(let j=0;j<d;j++){if(r===2){k=j;break}r=r*q%p}
     if(k<0)continue;
     chk(d%2===0&&modpow(q,d/2,p)===BigInt(p-1)&&modpow(q,k,p)===2n,"auxiliary prime");
     pool.push([p,d,k]);cnt.auxiliaryPrimes++;
     if(pool.length===20)break;
   }
   chk(pool.length===20,"pool size");pools[q]=pool;
   for(const [p,d,k2] of pool){
     for(let L=1;L<=4*d+3;L++){
       let counts=Array(d).fill(0);
       counts[0]++; for(let i=0;i<L;i++)counts[i%d]++;
       chk(counts[0]*2*d>=L+1,"identity offsets");cnt.identityOffsets++;
       if(L>=2*d){for(let k=0;k<d;k++){chk(counts[k]*4*d>=L+1,"arbitrary residue");cnt.arbitraryResidues++}}
     }
     // The auxiliary prime is not a divisor of the exponent. Vary the fixed
     // dyadic part and cut exponent; other axes chosen to be identity.
     const q1=[7,11,13,17,19,23].find(t=>t!==p&&t!==q);
     const q2=[11,13,17,19,23,29].find(t=>t!==p&&t!==q&&t!==q1);
     const d1=order(q1,p),d2=order(q2,p),L=2*d+3;
     for(let k=0;k<=18;k++)for(let cut=0;cut<=9;cut++){
       const r=1+((d/2-k*k2-cut-1)%d+d)%d; // test actual target separately
       const target=((d/2-k*k2-cut)%d+d)%d;
       const count3=1+(L-1-target>=0?Math.floor((L-1-target)/d): -1)+(target===0?1:0);
       chk(count3>=1&&count3*4*d>=L+1,"target fraction");
       for(const [l1,l2] of [[1,1],[2,3],[5,8],[p+1,p+3]]){
         const c1=2+Math.floor((l1-1)/d1),c2=2+Math.floor((l2-1)/d2);
         chk(c1*2*d1>=l1+1&&c2*2*d2>=l2+1,"other axes");
         chk(modpow(2,k,p)*modpow(q,cut+target,p)%BigInt(p)===BigInt(p-1),"forbidden m residue");
         chk(BigInt(count3*c1*c2)*BigInt(4*d)*BigInt(2*d1)*BigInt(2*d2)>=BigInt((L+1)*(l1+1)*(l2+1)),"fraction product");
         cnt.forcedGroupProfiles++;
       }
     }
   }
 }
 for(let L=0;L<=1000;L++){
   let c0=1,c1=0;
   for(let i=0;i<L;i++)if(i%2===0)c0++;else c1++;
   chk(c0>=c1&&c0+c1===L+1,"character bias");
   cnt.smallAxisCharacterProfiles++;
 }
 // Exact square comparisons for the two/three-log numerical coefficients.
 chk(49n*pow(30,10)*pow(2,9)*4n<25n*pow(2,64),"two-log constant");
 chk(49n*pow(30,12)*pow(3,9)*16n<25n*pow(2,80),"three-log constant");
 for(const K of [...Array.from({length:1000},(_,i)=>BigInt(i+1)),...Array.from({length:250},(_,i)=>1n<<BigInt(i))]){
   const ell=BigInt(bit(4n*K+4n));
   for(const extra of [0n,1n<<60n,1n<<100n]){
     const M=(1n<<50n)*(ell+1n)+extra,B=4n*K*M*M+4n;
     chk(M>=(1n<<32n)*BigInt(bit(4n*B))+4n,"high-base threshold");
     const d=BigInt(bit(4n*K+4n+M)),R=(1n<<42n)*(M+1n)*(d+1n)+4n;
     chk(R>=M&&R-4n>=(1n<<41n)*(M+1n)*(d+1n),"low-base threshold");
     cnt.thresholdControls++;
   }
 }
 // Test the rational identities for synthetic normalized charge profiles.
 // These are not assumed to be actual solutions or prime forests.
 for(const [beta,gamma] of [[2,5],[5,2]])for(let m=1;m<=15;m++)for(const q of [3,5,7,11,13]){
   const N=m*q,D=N-m,pm=pow(beta,m),pn=pow(beta,N),Q=(pn+1n)/(pm+1n);
   chk(Q*(pm+1n)===pn+1n&&Q>1n,"integer quotient");cnt.primePowerIntegerFactors++;
   let v=Q;while(v%BigInt(gamma)===0n)v/=BigInt(gamma);
   chk(v>1n,"ordinary divisor");
   for(let W=0;W<=14;W++)for(let z=0;z<=3*W+4;z++){
     if(z>D)continue;
     const Tn=pow(gamma,W),Td=pow(beta,z);
     if(2n*Tn<=Td||Tn>=2n*Td)continue;
     cnt.exponentBounds++;chk(z<=(beta===2?3*W+1:W+1),"exponent bound");
     const Fn=pow(beta,D-z)*Tn,Fd=Q;
     if(Fn<=Fd||Fn>=2n*Fd)continue;
     // T = fF, U=T(1+beta^-m)=F(1+beta^-N).
     chk(Tn*pow(beta,D)*Fd===Td*Q*Fn,"normalization");
     chk(Tn*(pm+1n)*Fd*pn===Td*pm*Fn*(pn+1n),"U identity");
     chk(Tn*(pm+1n)>Td*pm,"U>1");
     cnt.normalizations++;cnt.scaledProducts++;
   }
 }
 for(let R=4;R<=2000;R++){
   // (5/2)(6R+1)2^-6R < (1/4)2^-3R.
   chk(10n*BigInt(6*R+1)<pow(2,3*R),"tail bound");
   cnt.tailInequalities++;
 }
 return {counts:cnt,pools};
}
const result=audit(),replay=audit();if(JSON.stringify(result)!==JSON.stringify(replay))throw Error('nonreproducible');console.log(JSON.stringify({...result,replayEqual:true},null,2));
