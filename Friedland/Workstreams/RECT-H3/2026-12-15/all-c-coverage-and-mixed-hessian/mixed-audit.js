// node mixed_audit.js
"use strict";
function verify() {
 let total=0, cases=0;
 function ck(ok){ if(!ok) throw Error(String(total)); total++ }
 ck(100n*100n>99n*101n);
 ck((2n*798n*100n+101n)*1000n<1013n*2n*798n*99n);
 ck(1013n*400n<1020n*398n);
 ck(399n*1000n>498n*800n);
 ck(498-20>470 && 500-20>470);
 ck(9900-25>9870 && 9900-25-19>9850);
 ck(1600*985>1500*1000);
 ck(200*60+1000<=217*60 && 30*400+1000<=217*60);
 ck(430*400+2000<=435*400 && 435*2<970);
 ck(1013*150*400<77000*798 && 1013*2+1000<10*400);
 ck(500*423>1013*150);
 for(let X=1n; X<=120n; X++){
  for(let v=1n;v<=8n;v++){
   const a=(1000n+v)*X,b=a*X,c=200n*X*b,L=a+b-2n,N=a*b;
   const E=N*L/(L+c),r=N-E,Hbase=c-L;
   ck(c<(a-1n)*(b-1n) && E>=2n*L);
   ck(1000n*X*r*L <=(1000n*X+13n)*E*Hbase);
   for(const m of [(15n*a+99n)/100n,a,L-1n]) {
    const x=(m+5n*X-1n)/(5n*X),y=(6n*X*E+L-1n)/L,e=((m<a?m:a)+1n)/2n;
    ck(x*X*100n<47n*m && (x+y)*100n<47n*m);
    ck((x*y+m-e)*Hbase>=r*m && 97n*e>100n*(x+y));
   }
   cases++
  }
 }
 return "PASS: "+total+" integer checks, "+cases+" format samples; no full tangent computations or Lean checks.";
}
console.log(verify());
