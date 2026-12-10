// Exact regression only; composite synthetic labels are not UPN/H2 witnesses.
function replay(){
 const n={profiles:0,positiveDecorated:0,positivePure:0,decoratedIdentities:0,pureIdentities:0,decoratedCongruences:0,pureCongruences:0,quotientSystems:0,quotientProductCongruences:0,exactCancellationFixtures:0,smallCProfiles:0,smallEndpointProfiles:0,positiveCancellationBounds:0,tripleProfiles:0,tripleCongruences:0,leafSubsets:0,leafWeights:0,margins:0};
 const pow=k=>1n<<BigInt(k),abs=x=>x<0n?-x:x;
 function ck(b,s){if(!b)throw Error(s||"assertion");}
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
 function bits(a){return a.toString(2).length-1;}
 function congr(a,b,m){ck(m>=0);return (a-b)%pow(m)===0n;}
 let seed=105210;function rnd(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;}
 function odd(m){return 3n+2n*BigInt(rnd(m));}
 function oddAbove(a,b){let c=a/b+1n;if(c%2n===0n)c++;return c;}
 function profile(C,q,r,h,j,l,decorated){
   const Q=C*q*r,k=bits(Q),t=pow(k),d=Q-t,H=pow(h),J=pow(j),L=pow(l),U=H*L;
   ck(Q>t&&Q<2n*t&&d%2n===1n);
   const A=C*r,B=C*q,E=J*d-B,R=decorated?L*q+1n:L+1n;
   const p=decorated?H-1n:H*q-1n,s=U*q-R,vprime=J*r-1n;
   const d1=H*d-(decorated?Q:A),D0=L*d1-A,d2=decorated?J*d1-B*p:J*d1-C*p;
   const f=C*s*vprime-pow(k+h+j+l);
   ck(D0===U*d-R*A&&f===J*D0-C*s&&f===L*d2-C*vprime);
   ck(E*D0===C*R*t+d*f);
   ck(r*vprime*D0===r*U*t+r*r*f); // equivalent to vprime*D0=U*t+r*f
   ck(q*D0+R*d===U*q*d-R*t);
   ck(r*E+d===J*r*d-t);
   if(decorated){
     ck(d2+E===H*E-J*t);
     ck(q*f+R*E===U*q*E-R*J*t);
     ck(congr(r*d2,d,Math.min(k,h,j)));
     ck(congr(q*f+R*E,0n,Math.min(k,h+l)));
     n.decoratedIdentities+=8;n.decoratedCongruences+=2;
     if(j>=l){
       ck((f-C)%L===0n);
       const v=(f-C)/L,X=J/L,m=Math.min(h,j-l,k);
       ck(v+E===H*E-J*t-X*C*r);
       ck(congr(C*q,v,m)&&congr(C*d,v*C*r,m));
       n.quotientProductCongruences+=2;
       if(h+l>=j){
         const Y=H*L/J;
         ck((E+v)%X===0n);
         const M=(E+v)/X;
         ck(X*Y===H);
         ck(M+C*r===Y*E-L*t);
         ck(H*M-L*t===M+C*r+Y*v);
         ck(C*q===X*(L*d-M)+v);
         n.quotientSystems++;
         if(H*M===L*t){
           ck(C*r===-Y*v-M&&congr(C*d,-M*v,Math.min(j-l,h+l-j,k)));
           n.exactCancellationFixtures++;
         }
       }
     }
     if(d1>0n&&d2>0n&&D0>0n&&E>0n&&f>0n){
       n.positiveDecorated++;
       if(H*d>t&&2n*d*d<t&&d*f<t){
         ck(2n*d*d1>=t);
         if(L*q>8n*d){ck(2n*D0>L*d1);ck(E<16n*B*d);n.positiveCancellationBounds++;}
       }
     }
   }else{
     ck(q*d1+d===H*q*d-t);
     ck(q*d2+E===H*q*E-J*t);
     ck(q*f+R*E===U*q*E-R*J*t);
     ck(congr(q*f+R*E,0n,Math.min(k,h+l)));
     ck(congr(D0+r*f,0n,Math.min(j,k)));
     ck(congr(f,C,Math.min(l,j)));
     ck(congr(f,C*R,Math.min(h+l,j)));
     n.pureIdentities+=9;n.pureCongruences+=4;
     if(d1>0n&&d2>0n&&D0>0n&&E>0n&&f>0n)n.positivePure++;
   }
   if(C<256n)n.smallCProfiles++;
   if(f>0n&&d*f<t)n.smallEndpointProfiles++;
   n.profiles++;
 }
 for(let i=0;i<2400;i++){
   const k=32+rnd(190),C=1n+2n*BigInt(rnd(40)),q=odd(10000),r=oddAbove(pow(k),C*q),Q=C*q*r,d=Q-pow(k);
   if(Q>=pow(k+1))continue;
   let h=Math.max(1,bits(Q/d)+1+rnd(3)),j=Math.max(1,bits(C*q/d)+1+rnd(3)),l=1+rnd(12);
   profile(C,q,r,h,j,l,true);profile(C,q,r,h,j,l,false);
 }
 for(let i=0;i<1800;i++){
   const k=64+rnd(180),q=odd(200),r=odd(200),h=1+rnd(30),j=1+rnd(30),l=1+rnd(12);
   for(const decorated of [true,false]){
     const H=pow(h),J=pow(j),L=pow(l),s=H*L*q-(decorated?L*q+1n:L+1n),v=J*r-1n;
     const C=oddAbove(pow(k+h+j+l),s*v);
     profile(C,q,r,h,j,l,decorated);
   }
 }
 // Exact quotient cancellation fixtures; inspect even nonprime rows and small scales.
 for(let q=3n;q<=21n;q+=2n)for(let r=3n;r<=21n;r+=2n)for(let C=1n;C<=7n;C+=2n)
 for(let h=1;h<=5;h++)for(let j=1;j<=4;j++)for(let l=1;l<=3;l++){
   profile(C,q,r,h,j,l,true);
 }
 // Three independent rows: the designated singleton E equals the residue of P*d3.
 for(let i=0;i<4000;i++){
   const C=odd(80),q=[odd(100),odd(100),odd(100)],h=[1+rnd(80),1+rnd(80),1+rnd(80)];
   const Q=C*q[0]*q[1]*q[2],k=bits(Q),t=pow(k),d=Q-t,H=h.map(pow);
   const f=C*q.reduce((a,p,j)=>a*(H[j]*p-1n),1n)-pow(k+h[0]+h[1]+h[2]);
   ck(congr(f,-C,Math.min(...h)));n.tripleCongruences++;
   for(let a=0;a<3;a++){const j=(a+1)%3,l=(a+2)%3,P=q[j]*q[l],E=H[a]*d-C*P;
     ck(congr(P*f,E,Math.min(k,h[j],h[l])));n.tripleCongruences++;
   }n.tripleProfiles++;
 }
 function R(a,b=1n){let g=gcd(a,b);return[a/g,b/g];}
 function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
 function mul(a,b){return R(a[0]*b[0],a[1]*b[1]);}
 function le(a,b){return a[0]*b[1]<=b[0]*a[1];}
 const ps=[3n,5n,7n,11n,13n,17n];
 for(let mask=0;mask<64;mask++){
   const S=ps.filter((p,i)=>mask&(1<<i)),a=Array.from({length:S.length+1},()=>R(0n)),e=[R(1n)];let T=R(0n);
   for(const p of S){const w=R(1n,p-1n);T=add(T,w);e.push(R(0n));for(let j=e.length-1;j>0;j--)e[j]=add(e[j],mul(e[j-1],w));}
   function visit(i,M,c){if(i===S.length){a[c]=add(a[c],R(7n,8n*M));return;}for(let j=0;j<3;j++)visit(i+1,M*S[i]**BigInt(j),c+(j>0?1:0));}
   visit(0,1n,0);let t=R(1n);for(let j=0;j<e.length;j++){if(j)t=mul(mul(t,T),R(1n,BigInt(j)));ck(le(a[j],e[j])&&le(e[j],t));n.leafWeights++;}n.leafSubsets++;
 }
 // Logarithmic margins as exact integer numerators over 10^6, with room for all additive constants.
 const one=1000000n,b=25001n,g=10000n,t=129000n,s=70000n,u=160000n,xcap=538000n,a=200000n,w=130000n;
 const margins=[
   975000n*5129n-5000n*one,129000n*1000n-25000n*5129n,
   one-b-(g+4n*b),one-b-(b+t),s-2n*b,
   one-b-s-(g+b+2n*s)-(t+g+s),
   u-b-t,2n*xcap-one-3n*b,one-g-xcap,
   one-b-xcap-(g+b),s-b-(g+b),one-b-(g+xcap+t),
   one-b-a-(g+w+b+2n*a),one-b-a-(a+t),
   one-b-a-(g+2n*b+3n*a),one-(g+2n*b+3n*a),
   one-b-a-(g+b+2n*a),one-(g+w+2n*b+3n*a),
   a-b-g-w,w-t,one-2n*b-2n*w-(b+w+t),
   8n*one-7n*one
 ];
 for(const m of margins){ck(m>0n&&m*10000000n>100n*one,"margin "+m);n.margins++;}
 return n;
}
const a=replay(),b=replay();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('nonreproducible');console.log(JSON.stringify(a));
