// node ten_check.js
"use strict";
function audit(){
 let checks=0,formats=0,small=0;
 function ck(ok){checks++; if(!ok) throw Error(checks);}
 ck(32*100000>33*96969);
 ck((132-125)*4000-132*125>28*400);
 ck((239-100-132)*4000>239*100);
 ck(999*4>5*(239+560));
 ck(100*(4000+239)<4000*106);
 ck(1040>1033);
 ck(130*270+202000<879*270);
 ck(9375*919>852*10000);
 ck(670*430>1033*270);
 ck(399n*619n*609n*100n>60n*629n**3n);
 ck(60n*48n**2n*10n**6n>125n*1032n**3n);
 for(let X=4n;X<1004n;X++){
  for(const ax of [20n,25n,35n,500n]){
   const a= ax*X<1000n?1000n:ax*X, b=a*X,L=a+b-2n,N=a*b,c=10n*X*b;
   const E=N*L/(L+c),r=N-E;
   if(c>=N-L-1n||E<2n*L)continue;
   ck(96969n*N<100000n*r);
   ck(1000n*X*r*L <=(1000n*X+132n)*E*(c-L));
   for(const m of [(27n*a+99n)/100n,a,L-1n]){
    const x=(52n*m+100n*X-1n)/(100n*X),y=(2n*E*X+L-1n)/L;
    const e=m<92n*a/100n?m:92n*a/100n;
    ck(x<=(56n*m+100n*X-1n)/(100n*X) && 1000n*y<788n*m && x+y<=m);
    ck((x*y+m-e)*(c-L)>=r*m && 9375n*e*(E-L)>10000n*(x+y)*L);
   }
   formats++;
  }
  const a=650n*X>48n*X*X?650n*X:48n*X*X,b=a*X,L=a+b-2n,N=a*b,c=10n*X*b-1n;
  const t=N/(L+c);
  ck(t>=62n && (t-22n)*t*(t-1n)>L);
  ck(N>2n*(50n*X*b+L));small++;
 }
 return "PASS: "+checks+" exact checks, "+formats+" high-c and "+small+" transition samples; no tangent or Lean verification.";
}
console.log(audit());
