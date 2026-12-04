// Reproduce: node audit.mjs
function audit(){
 const counts={syntheticTrees:0,affineExpansions:0,divisibilityInputs:0,divisibilityHits:0,nearestMultipleChecks:0,congruencePairs:0,congruenceHits:0,nonunitCoefficientHits:0,coefficientCounts:0,quotientBounds:0,sourceRoots:0,sourceFactorizationRows:0,thresholdEndpoints:0,primeSieveChecks:0,rootMassControls:0};
 const ck=(v,m)=>{if(!v)throw Error(m)};
 const P=n=>1n<<BigInt(n);
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const bits=n=>n.toString(2).length;
 function powmod(a,b,m){let r=1n%m;a%=m;while(b){if(b&1n)r=r*a%m;a=a*a%m;b>>=1n}return r}
 function ord(m){ck(m>1n&&m%2n===1n,"odd modulus");let r=2n%m,k=1;while(r!==1n){r=r*2n%m;k++;}return k}
 function isqrt(n){if(n<2n)return n;let x=P(Math.ceil(bits(n)/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
 let state=1052;
 const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 // Synthetic ordinary-tree algebra. Labels may be composite/repeated.
 for(let run=0;run<400;run++){
   const N=1+rand(14),child=Array.from({length:N},()=>[]),h=[],w=[],p=[],parent=Array(N).fill(-1);
   for(let v=0;v<N-1;v++){let j=v+1+rand(N-v-1);child[j].push(v);parent[v]=j}
   for(let v=0;v<N;v++){
     h[v]=1+rand(12);w[v]=rand(4);
     if(child[v].length===0&&h[v]===1&&w[v]===0)h[v]=2;
     p[v]=P(h[v])*5n**BigInt(w[v])*child[v].reduce((a,j)=>a*p[j],1n)-1n;
     ck(p[v]>=3n&&p[v]%2n===1n,"synthetic positive label");
   }
   const H=h.reduce((a,b)=>a+b,0),W=w.reduce((a,b)=>a+b,0);
   for(let v=0;v<N;v++){
     let C=5n**BigInt(w[v])*child[v].reduce((a,j)=>a*p[j],1n),D=1n,u=v;
     while(parent[u]!==-1){
       let z=parent[u],m=P(h[z])*5n**BigInt(w[z])*child[z].filter(j=>j!==u).reduce((a,j)=>a*p[j],1n);
       C*=m;D=m*D+1n;u=z;
     }
     const L=1+H-h[v]+3*W;
     ck(u===N-1&&C*P(h[v])-D===p[u],"affine equality");
     ck(C>=1n&&C<=P(L-1)&&D>=1n&&D%2n===1n&&D<2n*C,"coefficient bound");
     counts.affineExpansions++;
   }
   counts.syntheticTrees++;
 }
 // Exact divisibility and nearest-multiple inequality, with arbitrary odd labels.
 for(let C=1;C<=16;C++)for(let D=1;D<2*C;D+=2){
   const L=Math.max(1,bits(BigInt(C)),bits(BigInt(D)));
   for(let h=1;h<=24;h++){
     const p=BigInt(C)*P(h)-BigInt(D);
     if(p<=1n)continue;
     for(let s=1;s<=65;s+=2){
       counts.divisibilityInputs++;
       const n=2*s;
       if(powmod(2n,BigInt(n),p)!==p-1n)continue;
       counts.divisibilityHits++;
       const j=Math.floor((2*n+h)/(2*h)),r=n-j*h;
       ck(Math.abs(r)*2<=h&&j*h<=n+h,"rounding");
       const cj=BigInt(C)**BigInt(j),dj=BigInt(D)**BigInt(j);
       const z=r>=0?P(r)*dj+cj:dj+P(-r)*cj;
       ck(z>0n&&z%p===0n&&z<=P(j*L+Math.abs(r)+1),"positive multiple");
       ck(h*h<=4*s*L+(2*L+4)*h,"height inequality");
       ck(h<=6*L+2*Math.sqrt(s*L),"height bound control");
       counts.nearestMultipleChecks++;
     }
   }
 }
 // Modular progressions, including composite moduli and nonunit coefficients.
 const Hmax=120;
 for(let M=3;M<=151;M+=2)for(let C=1;C<=12;C++)if(C<M)for(let D=1;D<2*C;D+=2){
   let g=gcd(BigInt(C),BigInt(M)),mod=BigInt(M)/g,o=ord(mod),hs=[],r=1n%BigInt(M);
   ck(P(o)>=mod+1n,"order size");
   for(let h=1;h<=Hmax;h++){
     r=r*2n%BigInt(M);
     if((BigInt(C)*r-BigInt(D+1))%BigInt(M)===0n)hs.push(h);
   }
   ck(hs.every(h=>(h-hs[0])%o===0)&&hs.length<=1+Math.floor((Hmax-1)/o),"residue class");
   if(hs.length){ck(BigInt(D+1)%g===0n,"gcd divisibility");counts.congruenceHits+=hs.length;if(g>1n)counts.nonunitCoefficientHits+=hs.length;}
   counts.congruencePairs++;
 }
 for(let K=1;K<=12;K++){let m=P(K-1),A=m*m;ck(m*(m+1n)/2n<=A,"pair count");counts.coefficientCounts++}
 // Signed quotient integer identity and mass bound; no primality claim here.
 const chi=d=>d%8===1||d%8===7?1:-1;
 const B=d=>P(d)-BigInt(chi(d))*P((d+1)/2)+1n;
 const C=d=>P(d)+BigInt(chi(d))*P((d+1)/2)+1n;
 function fsmall(n){let a=[];for(let p=2;p*p<=n;p++)if(n%p===0){let k=0;while(n%p===0){n/=p;k++}a.push([p,k])}if(n>1)a.push([n,1]);return a}
 function fbig(n){let a=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){if(n%p)continue;let k=0;while(n%p===0n){n/=p;k++}a.push([p,k]);}if(n>1n)a.push([n,1]);return a}
 for(let s=3;s<=501;s+=2){
   if(s%5===0)continue;
   ck(B(s)*C(s)===P(2*s)+1n&&B(s)%5n!==0n&&C(s)%5n===0n&&C(s)%25n!==0n,"signed source");
   for(const [q,j] of fsmall(s)){
     let t=s/q,M=q**j;
     for(const fun of [B,C]){
       const V=fun(s),U=fun(t);ck(V%U===0n&&5n*(V/U)>P(s-t),"quotient mass");
       counts.quotientBounds++;
       if(s<=33){
         const full=fbig(V).filter(([p,k])=>p!==5n);
         if(full.some(([p,k])=>k!==1))continue;
         const fq=fbig(V/U);
         ck(fq.every(([p,k])=>k===1&&p!==5n),"ordinary quotient squarefree");
         for(const [p,k] of fq){
           ck((p-1n)%BigInt(M)===0n,"actual root order modulus");
           ck(powmod(2n,BigInt(2*s),p)===p-1n&&powmod(2n,BigInt(2*t),p)!==p-1n,"full/not old source");
           counts.sourceRoots++;
         }
         counts.sourceFactorizationRows++;
       }
     }
   }
 }
 // Exact integer forms of the universal threshold estimates.
 for(let b=65536;b<=65536+4000;b+=7){
   const K=Math.floor((bits(BigInt(b))-1)/4);
   ck(K>=1&&K<=b/2&&BigInt(48*K)**2n<=BigInt(b),"48K<=sqrt b");
   ck(64n*BigInt(b*K)<=P(b)&&36n*BigInt(K)<=P(b),"first mass and height threshold");
   ck(P(4*(K-1))*16n<=BigInt(b),"A<=sqrt(b)/4");
   counts.thresholdEndpoints++;
 }
 // Integer low-residual counting envelope; labels here need not be primes.
 for(let M=7;M<=121;M+=2){
   for(let K=1;K<=3;K++){
     const s=M*37,cap=isqrt(9n*BigInt(s*K)),A=P(2*K-2),cm=P(K-1);
     if(cm>=BigInt(M)||36*K>s)continue;
     let omin=Infinity,total=0,maxh=Number(cap);
     for(let g=1n;g<=cm;g++)if(BigInt(M)%g===0n)omin=Math.min(omin,ord(BigInt(M)/g));
     for(let c=1n;c<=cm;c++)for(let d=1n;d<2n*c;d+=2n){
       let r=1n%BigInt(M);
       for(let h=1;h<=maxh;h++){r=2n*r%BigInt(M);if((c*r-d-1n)%BigInt(M)===0n)total++}
     }
     ck(BigInt(total)*BigInt(omin)<=A*(BigInt(omin)+cap),"count bound");
     ck((cap+BigInt(K))**2n<=16n*BigInt(s*K),"log mass bound");
     counts.rootMassControls++;
   }
 }
 // The auxiliary elementary Chebyshev estimate on a finite integer range.
 const N=100000,sieve=new Uint8Array(N+1);sieve.fill(1);sieve[0]=sieve[1]=0;
 for(let p=2;p*p<=N;p++)if(sieve[p])for(let j=p*p;j<=N;j+=p)sieve[j]=0;
 let pc=0;for(let x=1;x<=N;x++){pc+=sieve[x];if(x>=16){ck(pc*Math.ceil(Math.log2(x))<=9*x,"prime count control");counts.primeSieveChecks++;}}
 return {status:"EXACT_CORE_CHECKS_PASSED",counts,scope:"Finite arithmetic controls, synthetic trees and exact small source factors; not actual H2 solutions or proof by numerical testing.",floatingPoint:"Only supplementary finite comparisons of square-root height and prime count use Math.sqrt/log2; the central affine, modular, divisibility, counting and threshold checks use exact BigInt/integer comparisons."};
}
console.log(JSON.stringify(audit(),null,2));
