// Exact regression for mixed checkpoint identities and harmonic smooth weights. Not proof by enumeration.
function check(){
 const counts={forkProfiles:0,splitProfiles:0,positiveFork:0,positiveSplit:0,congruences:0,forkResiduals:0,splitResiduals:0,residualSearch:0,elementarySymmetric:0,smoothProfiles:0,marginChecks:0,factorialControls:0,largeKControls:0};
 const pow=h=>1n<<BigInt(h), abs=n=>n<0n?-n:n;
 function ok(b,s){if(!b)throw Error(s||"assert");}
 function v2(n){ok(n!==0n);n=abs(n);let h=0;while(n%2n===0n){n/=2n;h++;}return h;}
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
 function rat(n,d=1n){let g=gcd(n,d);return[n/g,d/g];}
 function add(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
 function mul(a,b){return rat(a[0]*b[0],a[1]*b[1]);}
 function le(a,b){return a[0]*b[1]<=b[0]*a[1];}
 let seed=105210;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
 function profile(k,b,c,h,j,l,Q){
 const t=pow(k),d=Q-t,H=pow(h),J=pow(j),L=pow(l),P=b*c;
 ok(Q%P===0n&&Q%2n===1n&&d>0n&&d<t);
 const p=H-1n,r=J*b-1n,d1=H*d-Q;
 const d2=H*J*d-Q/b*(H+J*b-1n);
 ok(d2===J*d1-Q/b*p);
 ok((b*d2-d)%pow(Math.min(k,h,j))===0n);counts.congruences++;
 const k3=k+h+j+l;
 const fork=L*d2-Q/P;
 const split=L*d2-Q/P*r;
 ok(fork===Q/P*(L*c*p*r-1n)-pow(k3));
 ok(split===Q/P*(L*c*p-1n)*r-pow(k3));
 ok(P*fork===L*H*J*P*d-Q*(L*c*(H+J*b-1n)+1n));
 ok(P*split===L*H*J*P*d-Q*(L*c*H+(L*c+1n)*J*b-(L*c+1n)));
 ok((P*fork-(L*c-1n)*d)%pow(Math.min(k,h,j))===0n);
 ok((P*split-(L*c+1n)*d)%pow(Math.min(k,h,j))===0n);
 ok((P*split-d)%pow(Math.min(k,h,j,l))===0n);counts.congruences+=3;
 counts.forkProfiles++;counts.splitProfiles++;
 if(d1>0n&&d2>0n&&fork>0n)counts.positiveFork++;
 if(d1>0n&&d2>0n&&split>0n)counts.positiveSplit++;
 if(fork>0n&&P*fork===(L*c-1n)*d){
 ok(c===1n&&b*d2-d>0n);
 ok(L*(b*d2-d)===t);
 const E=H*J*b-J*b-H;
 ok(E*d===t*(J*b+H-1n)+b*d2-d);
 ok(v2(E)===k-l);
 counts.forkResiduals++;
 }
 if(split>0n&&P*split===(L*c+1n)*d){
 ok(c===1n&&(L+1n)%b===0n);
 const R=L+1n,T=L*H,C=Q/b,r0=R/b;
 ok(C*(T*(J*b-1n)-R*J*b)===t*(T*J-r0));
 ok(v2(T*(J*b-1n)-R*J*b)===k);
 ok(d*T*J*b===Q*(T+R*J*b)-R*t);
 if(j<h+l){ok(j===k);const A=T/J;ok(A*(d*b*J-Q)===R*(b*Q-1n));ok((A*d+R*(b*d-1n))%J===0n);}
 else if(j>h+l){ok(h+l===k);const A=J/T;ok(A*b*(d*T-R*Q)===Q-R);}
 else {ok(k>j);const K=pow(k-j);ok(J*(b*d-K*(1n+R*b))===d*(1n+R*b)-K*R);}
 counts.splitResiduals++;
 }
 }
 for(let i=0;i<5000;i++){
 const k=64+rnd(500),b=BigInt(1+2*rnd(100)),c=BigInt(1+2*rnd(100)),P=b*c;
 let r=pow(k)/P+1n;if(r%2n===0n)r++;
 const h=1+rnd(k+10),j=1+rnd(k+10),l=1+rnd(40);
 profile(k,b,c,h,j,l,P*r);
 }
 // Search all exact residual-equality candidates in this small box,
 // solving the linear equation for Q rather than scanning Q.
 for(let b=1n;b<=31n;b+=2n)for(let h=1;h<=9;h++)for(let j=1;j<=9;j++)for(let l=1;l<=7;l++){
 const H=pow(h),J=pow(j),L=pow(l),T=L*H,R=L+1n;
 for(const [N,D] of [[L*H*J*b-L+1n,L*(H*J*b-H-J*b)],[T*J*b-R,T*(J*b-1n)-R*J*b]]){
 counts.residualSearch++;
 if(N<=0n||D<=0n)continue;
 const k=v2(D);if(k<1)continue;
 const denominator=D/pow(k);if(N%denominator!==0n)continue;
 const Q=N/denominator;if(Q%b||Q%2n!==1n||Q<=pow(k)||Q>=pow(k+1))continue;
 profile(k,b,1n,h,j,l,Q);
 }
 }
 // Exact elementary-symmetric factorial majorant.
 const primes=[3n,5n,7n,11n,13n,17n,19n,23n];
 for(let i=0;i<500;i++){
 let R=primes.filter(()=>rnd(4)!==0),E=[[1n,1n]],S=[0n,1n];
 for(const p of R){
 const w=rat(1n,p-1n);S=add(S,w);
 E.push([0n,1n]);for(let j=E.length-1;j>=1;j--)E[j]=add(E[j],mul(E[j-1],w));
 }
 let bound=[1n,1n];for(let j=0;j<E.length;j++){
 if(j)bound=mul(mul(bound,S),rat(1n,BigInt(j)));
 ok(le(E[j],bound));counts.elementarySymmetric++;
 }
 // finite truncation of the smooth leaf weight, grouped by distinct odd bases
 const truncated=Array.from({length:R.length+1},()=>[0n,1n]);
 function visit(i,M,r){if(i===R.length){truncated[r]=add(truncated[r],rat(15n,16n*M));return;}for(let e=0;e<3;e++)visit(i+1,M*R[i]**BigInt(e),r+(e?1:0));}
 if(R.length<=5){visit(0,1n,0);for(let j=0;j<E.length;j++){ok(le(truncated[j],E[j]));counts.smoothProfiles++;}}
 }
 // All margins are integer numerators at denominator 10^6, generous
 // additive error 100 and k>=10^7.
 const b=82001n,t=447000n,x=120000n,s=100000n,one=1000000n;
 const margins=[
 one-b-2n*x-t,one-2n*b-3n*x-t,one-3n*b-3n*x,
 one-b-2n*b,one-b-x-2n*x-2n*b,
 one-b-s-550000n,550000n-s-t,
 one-b-s-550000n-s-b,one-(550000n+s+b),
 one-2n*b,one-b-s-(550000n+2n*s),
 one-b-s-(550000n+s+b)
 ];
 for(const m of margins){ok(m>0n&&m*10000000n>100n*one);counts.marginChecks++;}
 for(let k=40;k<=120;k++){
 const n=BigInt(k+1);
 // 2 * 8/7 * (3/8)^(K+1) < 2^-38
 ok(16n*3n**n*pow(38)<7n*8n**n);
 counts.largeKControls++;
 // factorial lower bound via e<3: n! >= (n/3)^n
 let f=1n;for(let i=1n;i<=n;i++)f*=i;
 ok(f*3n**n>=n**n);counts.factorialControls++;
 }
 return counts;
}
const a=check(),b=check();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('nonreproducible');console.log(JSON.stringify(a));
