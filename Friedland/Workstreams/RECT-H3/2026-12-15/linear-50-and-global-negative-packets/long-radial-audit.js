// node long_radial_audit.js
"use strict";
function verify() {
 let checks=0, samples=0;
 function ck(ok){ if(!ok) throw Error(String(checks));checks++; }
 const fact=n=>n<2n?1n:n*fact(n-1n);
 ck(102*99>10000 && 1011*99>100000);
 ck(1011*200<1023*198);
 ck(499-23>470);
 ck(36+10<47 && 102*121<15000);
 ck(fact(30n)/(fact(20n)*fact(10n))===30045015n);
 ck(30045015>200**2*8**3 && 4*108>2*148);
 ck(22n**20n>200n**2n*8n**3n*fact(20n));
 ck(21*2026*6<360*990);
 ck(150*1000<76*1998 && 102*76<7800);
 ck(443*922>408000);
 ck(443*15+10<6700 && 443*100+900<52*900);
 ck(99000-67>98900 && 99000-134>98800);
 ck(1600*988>1340*1000);
 ck(520**2*8<(310*8-1000)**2);
 ck(520**2*8<(2560*8-2000*8-3000)**2);
 ck(450*380===171000 && 2560*310<4000*200);
 ck(520**2===67600*4);
 for(const a of [1000n,2000n,5000n,10000n,100000n,1000000n]){
  for(const X of [1n,2n,3n,4n,5n,7n,8n,9n,10n,12n,20n,100n,500n,1000n]){
   const b=a*X,L=a+b-2n,N=a*b;
   for(let k=51n;k<=99n;k+=3n){
    const c=k*N/100n,E=N*L/(c+L),r=N-E;
    if(c<200n*X*b || c>=(a-1n)*(b-1n) || E<=L || E>=2n*L) continue;
    ck(100n*r>99n*N && a>200n*X && r>5n*L+11n);
    const m=X<=8n?15n*a/100n:a/3n; // first endpoint or an interior sample
    const d=E-L, w=L-m;
    const u=c*d*m/((c-w)*L),s=d-u,p=E-m-u;
    if(u>0n){
     const t=(u+1n)*p/s+1n;
     ck(X<=8n?100n*t<67n*a:10000n*t*t<520n**2n*N/100n);
     if(X>8n) ck(100n*(a+t)<31n*b && 100n*(E+t+a)<256n*b);
    }
    samples++;
   }
  }
 }
 return "PASS: "+checks+" exact checks, "+samples+" format samples; no direct tangent or Lean checks.";
}
console.log(verify());
