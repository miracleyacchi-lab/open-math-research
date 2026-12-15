// node nine_halves_audit.js
"use strict";
function replay(){
 let checks=0, high=0, low=0, below50=0;
 function ck(ok){checks++; if(!ok) throw new Error("check "+checks)}
 ck(225*45>101*100);
 ck((22700-22500-148)*1000>227*225);
 ck((452*900-200000-227*900)*100>452*20);
 ck(99900>(530+452)*101);
 ck(100000+452<101000);
 ck(1990*9975>1985*10000);
 ck(495*2030>1002270);
 ck(453*1000<990*470 && 495*470+45311200<972*470*100);
 ck((495*101+200)*1000+45111200<95400*1000);
 ck(9955*979>954*10000);
 ck(100227*47<472*10000);
 ck(960*49528>100227*470);
 ck(960+16<980 && (470+32)*10<157*32);
 ck(11*100*100>452*243);
 ck(220n*242n*241n*100n>89n*243n**3n);
 ck(89n*121n*100n**3n>116n*452n**3n);
 for(let X=100n;X<1100n;X++){
  for(let at of [9n,10n,20n,50n,80n]){
   const a=at*X,b=a*X,L=a+b-2n,N=a*b,c=9n*X*b/2n;
   if(c>=N-L-1n)continue;
   const E=N*L/(L+c),r=N-E;
   if(E<2n*L)continue;
   ck(X>=100n && a>=1000n || at===9n && X<112n);
   if(a<1000n)continue;
   ck(9977n*N<10000n*r);
   ck(1000n*X*r*L < (1000n*X+227n)*(c-L)*E);
   for(const m of [(47n*a+99n)/100n,a,L-1n]){
    const x=(495n*m+1000n*X-1n)/(1000n*X), y=(203n*E*X+100n*L-1n)/(100n*L);
    const e=m<98n*a/100n?m:98n*a/100n;
    ck((x*y+m-e)*(c-L)>r*m);
    ck(100n*(x+y)<98n*m && 9955n*e*(E-L)>10000n*(x+y)*L);
   }
   high++; if(c<50n*X*b)below50++;
  }
  const a=11n*X*X,b=a*X,L=a+b-2n,N=a*b,c=(9n*X*b)/2n-1n;
  const E=N*L/(L+c), Q=E/L;
  ck(Q>=243n && (Q-22n)*Q*(Q-1n)>L);
  ck(N>2n*(50n*X*b+L));
  low++;
 }
 return "PASS: "+checks+" exact checks, "+high+" high-c and "+low+" transition format samples ("+below50+" high-c samples below former coefficient 50). No tangent or Lean verification.";
}
console.log(replay());
