// Exact arithmetic and normalized direct-contraction regression, not head ranks.
function replay(){
 const assert=(c,m)=>{if(!c)throw Error(m||"check failed")};
 const cd=(x,y)=>Math.floor((x+y-1)/y), C=(x,y)=>(x+y-1n)/y;
 const p=1009,mod=x=>((x%p)+p)%p;
 const pow=(x,n)=>{let r=1;for(;n;n=Math.floor(n/2),x=mod(x*x))if(n%2)r=mod(r*x);return r};
 const inv=x=>{assert(mod(x)!==0);return pow(mod(x),p-2)};
 let strata=0,high=0,endpoints=0,identityChecks=0,limitChecks=0;
 const groups=(a,k)=>{const l=a-k,s=5*k-4*a;if(s===1)return [1,0,l-1,1];const u=s%2;return [(s-3*u)/2,u,l,0]};
 const start=(a,k)=>{const h=(a+1)/2,d=4*k-3*a;let m=Math.max(a,cd(a*(a-2)**2-d*(a-2),2*d));return m+((h-m)%2+2)%2};
 for(let a=9;a<=1001;a+=2){
   const h=(a+1)/2, M=(a-2)*(a-3)/2;
   assert(start(a,a)===M&&M%2===h%2&&M>=a,"threshold");
   for(let k=Math.floor(3*a/4)+1;k<=a;k++){
     strata++;const d=4*k-3*a,y=h*h-k,x=y-2*(h-1),N=k*x+(a-k)*y,q=cd(N,d);
     assert(d>0&&x>0&&q*d>=N,"dimension");
     if(5*d>a){
       high++;const [b,u,c,g]=groups(a,k);assert([b,u,c,g].every(v=>Number.isInteger(v)&&v>=0),"group counts");assert(2*b+3*u+5*c+4*g===a&&2*b+3*u+4*c+3*g===k&&2*b+3*u+c===d,"allocation identities");
       assert(q>=(k===a?x:y)&&q*c>=(a-k)*y,"allocation capacity");
     }
     const lo=start(a,k),hi=d>4?start(a,k-1)-2:lo+1000;
     for(const m of [lo,hi])if(m>=lo){
       const A=BigInt(a),M=BigInt(m),Q=BigInt((m-h)/2),L=A+2n*M-2n,r=C(A*M*M,L),kk=r-A*Q;
       assert(kk===BigInt(k)&&Q*BigInt(d)-BigInt(N)===r*L-A*M*M&&Q*BigInt(d)>=BigInt(N),`endpoint ${a},${k},${m}`);endpoints++;
     }
   }
 }
 for(let n=2;n<=12;n++){
   const vals=[];for(let e=2;vals.length<n;e++)if(mod(1-pow(mod(-e),n)))vals.push(e);
   const G=(j,i,I)=>I===j?0:mod(19*(j+1)*(I+2)+7*(i+1)**2+13*(j+1)*(i+1)*(I+1));
   const coeff=(i,I,e)=>pow(mod(-e),(I-i+n)%n);
   for(let j=0;j<n;j++)for(let I=0;I<n;I++){
     const next=(j+1)%n, out=[];
     for(const e of vals){
       const den=mod(1-pow(mod(-e),n)), f=(i,I)=>mod(coeff(i,I,e)*inv(den));
       assert(mod(f(j,I)+e*f(next,I))===(j===I?1:0),"inverse");identityChecks++;
       const S=mod(f(j,I)*G(j,j,I)+e*f(next,I)*G(j,next,I)),normalized=mod(S*inv(e)*den);
       const want=I===j?0:mod(coeff(next,I,e)*(G(j,next,I)-G(j,j,I)));
       assert(normalized===want,"direct contraction");identityChecks++;out.push(normalized);
     }
     let atZero=0;
     for(let i=0;i<n;i++){let w=1;for(let j2=0;j2<n;j2++)if(i!==j2)w=mod(w*mod(-vals[j2])*inv(vals[i]-vals[j2]));atZero=mod(atZero+w*out[i]);}
     assert(atZero===(I===next?mod(G(j,next,I)-G(j,j,I)):0),"limit");limitChecks++;
   }
 }
 const anchors=[[9,21],[9,41],[11,36],[11,60],[11,144],[13,55],[13,83],[13,153]];
 for(const [a,m] of anchors){const h=(a+1)/2,q=(m-h)/2,k=cd(a*m*m,a+2*m-2)-a*q,d=4*k-3*a;assert(Number.isInteger(q)&&k<=a&&5*d>a,"anchor");}
 return {strata,high,endpoints,identityChecks,limitChecks,anchors,thresholds:[9,11,13,15,17,19,21,23,25,27,29,31,51,101,201,1001].map(a=>[a,(a-2)*(a-3)/2])};
}
console.log(JSON.stringify(replay(),null,2));
