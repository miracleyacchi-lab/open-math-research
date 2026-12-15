// node linear50_audit.js
"use strict";
function verify(){
 let tests=0, samples=0;
 function ck(x){tests++; if(!x) throw Error("test "+tests);}
 function fact(n){return n<2n?1n:n*fact(n-1n);}
 function choose(n,k){return fact(n)/fact(k)/fact(n-k);}
 ck(1043*960>1001040 && 1043*50<1089*48);
 ck(999-2*89>2*400 && 2000-1089>2*450);
 ck(25*10000>26*9615 && 1600*959>1500*1000);
 ck(300*17+2000 <418*17 && 300*170+1000<306*170);
 ck(999*12>539*22 && 73*100<43*170 && 920*749>674*1000);
 ck(1043*170<89*1998 && 1043*2+100<2300 && 500*411>1043*170);
 ck(1043*121<150000 && 1043*11<12000);
 ck(999*4>(89+12+680)*5 && 999*8>(89+12+770)*9);
 ck(choose(25n,14n)>250n**2n*4n**3n && choose(26n,14n)>125n**2n*8n**3n);
 ck(77**2*50000>(900*19)**2 && choose(33n,14n)*50n**4n>50000n**3n && 14*19>6*33);
 ck(15*2043*9<300*990 && 15*2043*21<770*990);
 ck(1043*76<80000 && 454*920>100*4*1043 && 454*15+10<6900);
 ck(2560*310<16000*50);
 for(const a of [1000n,1100n,2000n,10000n,100000n,1000000n]){
  for(const X10 of [10n,11n,12n,13n,20n,40n,50n,80n,81n,90n,100n,110n,150n,190n,210n,500n,1000n,10000n]){
   const b=a*X10/10n,L=a+b-2n,N=a*b;
   for(let k=0n;k<16n;k++){
    const c0=50n*b*b/a,c=c0+(N-L-2n-c0)*k/16n;
    if(c<c0 || c>=N-L-1n)continue;
    const E=N*L/(c+L),r=N-E;
    if(E<=L)continue;
    ck(1000n*b*L*r<(1000n*b+43n*a)*(c-L)*E);
    if(E>=2n*L){
     for(const m of [17n*a/100n,a,L-1n]){
      const x=(3n*m*a+10n*b-1n)/(10n*b),y=(36n*E*b+10n*L*a-1n)/(10n*L*a),e=(m<3n*a/4n?m:3n*a/4n);
      ck(100n*x*b<40n*m*a && 100n*y<45n*m && x+y<m);
      ck((x*y+m-e)*(c-L)>r*m && 92n*e*(E-L)>100n*(x+y)*L);
     }
    } else {
     ck(100n*r>99n*N && r>5n*L+11n);
     const Z100=100n*a*a/b;
     ck(Z100>=5000n);
    }
    samples++;
   }
  }
 }
 return "PASS: "+tests+" exact checks, "+samples+" format samples; no full tangent or Lean checks.";
}
console.log(verify());
