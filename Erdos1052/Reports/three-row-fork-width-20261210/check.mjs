// Exact arithmetic regressions; synthetic rows need not be prime; not an H2 solver.
function replay(){
 const out={profiles:0,positiveFork:0,positiveSplit:0,identities:0,congruences:0,forkInitialGap:0,forkEBounds:0,forkLargeBChecks:0,splitSmallConsumptionChecks:0,splitLargeConsumptionChecks:0,forcedEqualities:0,residualCandidates:0,wordBudgets:0,widthControls:0,rationalMargins:0};
 const pow=k=>1n<<BigInt(k),abs=x=>x<0n?-x:x;
 function ck(p,s){if(!p)throw Error(s||"assertion");}
 function v2(n){n=abs(n);ck(n>0n);let v=0;while(n%2n===0n){n/=2n;v++;}return v;}
 let seed=10520856;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
 function audit(k,Q,b,c,h,j,l){
  const t=pow(k),d=Q-t,H=pow(h),J=pow(j),L=pow(l),P=b*c,C=Q/P,A=H*d-Q,B=Q/b,E=J*d-B,R=L*c+1n,U=L*H;
  ck(Q%P===0n&&d>0n&&d<t&&d%2n===1n);
  const p=H-1n,r=J*b-1n,s=L*c*p-1n,d2=J*A-B*p,F=L*d2-C,S=L*d2-C*r,D0=L*A-Q/c;
  ck(E*A===B*t+d*d2);ck(d2+E===H*E-J*t);
  ck(F===C*(L*c*p*r-1n)-pow(k+h+j+l));
  ck(S===C*s*r-pow(k+h+j+l));ck(S===J*D0-C*s);
  ck(E*D0===C*R*t+d*S);
  ck(c*S+R*E===U*c*E-R*J*t);
  ck(c*D0+R*d===U*c*d-R*t);
  out.identities+=8;
  ck((b*d2-d)%pow(Math.min(k,h,j))===0n);
  ck((P*F-(L*c-1n)*d)%pow(Math.min(k,h,j))===0n);
  ck((P*S-R*d)%pow(Math.min(k,h,j))===0n);
  ck((S-C)%pow(Math.min(j,l))===0n);
  out.congruences+=4;out.profiles++;
  if(A>0n&&d2>0n&&F>0n){
   out.positiveFork++;ck(E>0n);
   if(H*d>t&&2n*d*d<t){
    ck(2n*d*A>=t);out.forkInitialGap++;
    if(F<Q&&d*F<t){ck(d2<Q&&E<4n*B*d);out.forkEBounds++;
     if(8n*d*F<t){ck(b<=64n*d*d);out.forkLargeBChecks++;}
    }
   }
   if(P*F===(L*c-1n)*d){ck(c===1n&&(L-1n)%b===0n);ck(L*(b*d2-d)===t);out.forcedEqualities++;}
  }
  if(A>0n&&d2>0n&&S>0n){
   out.positiveSplit++;ck(E>0n&&D0>0n);
   if(H*d>t&&2n*d*d<t&&d*S<t){
    ck(2n*d*A>=t);
    if(L*c<=8n*d&&2n*R*d*d<t){ck(2n*d*c*D0>=t&&E<36n*B*d*d);out.splitSmallConsumptionChecks++;}
    if(L*c>8n*d){ck(2n*D0>L*A&&E<16n*B*d&&J<17n*B);out.splitLargeConsumptionChecks++;}
   }
   if(P*S===R*d){ck(c===1n&&(L+1n)%b===0n);out.forcedEqualities++;}
  }
 }
 for(let i=0;i<6000;i++){
  let k=48+rnd(250),b=1n+2n*BigInt(rnd(150)),c=1n+2n*BigInt(rnd(150)),P=b*c;
  let a=pow(k)/P+1n;if(a%2n===0n)a++;
  let Q=P*a,d=Q-pow(k);
  let h=Math.max(1,(Q/d).toString(2).length+rnd(3)),H=pow(h),A=H*d-Q;
  let j=Math.max(1,((Q/b*(H-1n))/A).toString(2).length+rnd(3)),J=pow(j),d2=J*A-Q/b*(H-1n);
  let l=i%2===0?Math.max(1,(Q/P/d2).toString(2).length+rnd(3)):Math.max(1,(Q/P*(J*b-1n)/d2).toString(2).length+rnd(3));
  audit(k,Q,b,c,h,j,l);
 }
 // Targeted arithmetic fixtures found by separate small integer search.
 audit(7,135n,3n,1n,5,4,1);
 audit(5,33n,11n,3n,6,3,1);
 audit(7,135n,3n,45n,5,4,1);
 for(let b=1n;b<=25n;b+=2n)for(let h=1;h<=9;h++)for(let j=1;j<=9;j++)for(let l=1;l<=7;l++){
  const H=pow(h),J=pow(j),L=pow(l),U=L*H,R=L+1n;
  for(const [N,V] of [[L*H*J*b-L+1n,L*(H*J*b-H-J*b)],[U*J*b-R,U*(J*b-1n)-R*J*b]]){
   out.residualCandidates++;
   if(N<=0n||V<=0n)continue;
   const k=v2(V);if(k<1)continue;
   const den=V/pow(k);if(N%den)continue;
   const Q=N/den;if(Q%b||Q%2n===0n||Q<=pow(k)||Q>=pow(k+1))continue;
   audit(k,Q,b,1n,h,j,l);
  }
 }
 for(let n=1;n<=15;n++)for(let mask=0;mask<(1<<(n-1));mask++){
  let J=0,first=-1,prev=-1,long=0;for(let i=0;i<n;i++){
   const z=(mask>>i)&1;if(z){if(i>=2&&((mask>>(i-1))&1)&&((mask>>(i-2))&1))J++;}
   else{if(first<0)first=i;if(prev>=0&&i-prev>=4)long+=i-prev;prev=i;}
  }
  ck(first<=J+2&&long<=4*J);out.wordBudgets++;
 }
 for(let b=0;b<=5;b++)for(let c=0;c<=5;c++)for(let qb=0;qb<=1;qb++)for(let qc=0;qc<=1;qc++){
  if((b===0&&!qb)||(c===0&&!qc))continue;
  ck(2-b-c<=qb+qc);out.widthControls++;
 }
 const one=1000000n,b=82001n,x=165000n,t0=447000n,t1=274000n;
 const e=200000n,a=25001n,v=129000n,w=350000n,y=10000n,xmin=e-y,xmax=538000n;
 const margins=[
  one-2n*b,one-b-2n*x-t0,one-b-x-(b+2n*x+t1),
  one-b-x-(2n*b+2n*x),one-b-x-2n*(x+b),
  t1*1000n-82n*(3n*one+2n*x),
  w-e-v,one-a-e-(w+e+a),one-a-e-(2n*e+w),
  one-a-(v+y),xmin-4n*a,xmin-3n*a,
  xmin-y-2n*a-v,one-a-xmax-v,
  xmin-y-2n*a,2n*xmax-(one+3n*a),
  v*1000n-25n*5129000n
 ];
 for(const m of margins){ck(m>0n&&m*10000000n>100n*one);out.rationalMargins++;}
 return out;
}
const a=replay(),b=replay();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('nondeterministic');console.log(JSON.stringify(a));
