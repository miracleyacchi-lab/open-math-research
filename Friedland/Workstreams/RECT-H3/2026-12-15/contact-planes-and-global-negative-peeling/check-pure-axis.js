// node pure_audit.js; exact rational endpoint checks + finite nonemptiness samples.
// No tensor minors or Lean verification are asserted.
"use strict";
function replay() {
 let n = 0, samples = 0;
 function check(ok, what) {if(!ok) throw Error(what); n++}
 // X>=6/5, L>=19998, c>=48XL, Q>=2X.
 check((48n+19998n)*1000n*6n < 32n*19998n*(48n*6n-5n),"r/(c-L)");
 check((6000n+160n)*10000n**2n*6n*5n*1000n < 60n*6000n*9999n**2n*48n*11n, "u/m");
 check((500n-32n)*12n>(270n+60n)*17n,"pure expansion");
 check(27n**2n*96n>33n**2n*64n,"horizontal rank");
 check((33n**11n*10000n**3n)**2n*96n>(100n**11n*39916800n)**2n,"degree 11");
 check(12n*6n*100n<27n*(48n*6n-5n),"shadow");
 check(6160n*100n<6000n*8n*13n,"U/(aQ)");
 check(6160n*5n*10000n+6000n*288n<300n*6000n*288n,"t/a");
 check((935n-260n)*12n>1000n*5n, "dual contradiction");
 for(let x=5n;x<=1004n;x++){
  const a=3600n*x*x,b=x*(a-1n)+1n,L=a+b-2n,c=48n*x*L,N=a*b;
  const E=N*L/(L+c),r=N-E;
  check(a>=10000n && a<=b && b<c && c<(a-1n)*(b-1n),"strict");
  check(E>=2n*x*L && E>c && E/(b-1n)<=a,"gate");
  check((r*x)*1000n*L<(c-L)*E*(x*1000n+32n),"rounding");
  samples++;
 }
 return "PASS: "+n+" exact checks; "+samples+" unbounded-aspect family samples. No direct tangent or Lean verification.";
}
console.log(replay());
