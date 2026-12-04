// Node.js exact arithmetic regression; run node audit.mjs
function audit(){
 const counts={normalization:0,firstThreeBound:0,firstFiveBound:0,secondLeafBound:0,telescopes:0,continuationBounds:0,mod11Residues:0,oddPowerFactors:0,powerTwoIntervals:0,perfectPowerIntervals:0};
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const P=n=>2n**BigInt(n);
 const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
 const mul=(a,b)=>[a[0]*b[0],a[1]*b[1]];
 const inv=a=>[a[1],a[0]];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const frac=(a,b)=>{let g=gcd(a,b);return[a/g,b/g]};
 const product=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
 for(let h=13;h<=257;h++){
   const D=P(h-1),L=P(h)-1n,d=2*h-1;
   const f=[2n*D*D+2n*D+1n,2n*D*D];
   const ycap=[8n*D**6n+4n*D**3n+1n,8n*D**6n];
   const Fmin=mul(f,inv(ycap));
   // Test the universal real inequalities by cross multiplication.
   ck(lt([96n*D,96n*D-95n],Fmin),"first three gap");
   counts.firstThreeBound++;
   ck(lt([384n*D,384n*D-383n],Fmin),"first five gap");
   counts.firstFiveBound++;
   ck(lt([3n*D*D,3n*D*D-3n*D+2n],Fmin),"second leaf gap");
   counts.secondLeafBound++;
   for(let q of [3,7,11]){
     const t=d*q, E=P((t-1)/2);
     for(let sign of [-1n,1n]){
       const ft=[2n*E*E+sign*2n*E+1n,2n*E*E];
       ck(le(Fmin,mul(f,inv(ft))),"quotient lower");counts.normalization++;
     }
   }
   let p=L,F=frac(L+1n,L);
   for(let j=0;j<=h-1;j++){
     ck(eq(F,[(L+1n)*P(j),p]),"telescoping");
     const envelope=[8n*D*P(j),8n*D*P(j)-8n*P(j)+3n];
     ck(le(F,envelope),"stopping envelope");counts.telescopes++;
     if(j<h-1){
       for(let M of [8n,14n,32n]){
         const z=M*p-1n;
         ck(le(mul(F,[z+1n,z-1n]),envelope),"branch envelope");
         counts.continuationBounds++;
       }
       p=2n*p-1n; F=product(F,[p+1n,p]);
     }
   }
   ck(p===P(d)-P(h)+1n,"opposite factor");
   // Exact geometric bounds and their simplified denominators.
   let A=[32n*D-29n,32n*D], B=[12n*D-1n,12n*D];
   ck(le([96n*D-95n,96n*D],mul(A,B)),"three denominator");
   A=[128n*D-125n,128n*D];B=[48n*D-1n,48n*D];
   ck(le([384n*D-383n,384n*D],mul(A,B)),"five denominator");
   A=[4n*D*D-4n*D+3n,4n*D*D];B=[12n*D*D-1n,12n*D*D];
   ck(le([3n*D*D-3n*D+2n,3n*D*D],mul(A,B)),"second denominator");
 }
 const modpow=(a,n,p)=>{let r=1n;while(n){if(n&1n)r=r*a%p;a=a*a%p;n>>=1n}return r};
 for(let h=13;h<6013;h+=4){
   if(h%3===0||h%5===0||(2*h-1)%3===0||(2*h-1)%5===0)continue;
   const p1=(modpow(2n,BigInt(h+1),11n)+8n)%11n;
   const p3=(modpow(2n,BigInt(h+3),11n)+7n)%11n;
   ck((p1!==0n&&p3!==0n)===(h%60===1),"mod 60 implication");
   counts.mod11Residues++;
 }
 function pow2(n){return n>0&&(n&(n-1))===0}
 for(let q of [3,7,11,13,17,19,23,29,31]){
   for(let r=1;r<=80;r++){
     if(pow2(r))continue;
     let v=r;while(v%2===0)v/=2;
     let b=BigInt(q)**BigInt(r/v),f=(b+1n)/2n,H=(BigInt(q)**BigInt(r)+1n)/2n;
     ck(f>1n&&H>f&&H%f===0n,"odd exponent composite");counts.oddPowerFactors++;
   }
 }
 for(let r=1;r<=1024;r++)for(let k=1;k<=12;k++){
   if(Array.from({length:k},(_,j)=>pow2(r+j)).every(Boolean)){
     ck(k<=2&&(k!==2||r===1),"power two interval");counts.powerTwoIntervals++;
   }
 }
 for(let ell of [3,5,7,11,13])for(let r=0;r<100;r++)for(let k=1;k<=20;k++){
   if(Array.from({length:k},(_,j)=>(r+j)%ell!==0).every(Boolean)){
     ck(k<ell,"perfect-power interval");counts.perfectPowerIntervals++;
   }
 }
 return {status:"EXACT_CHECKS_PASSED",counts,scope:"Finite exact arithmetic regressions, including synthetic paths; not a proof by testing or a search for H2 solutions."}
}
console.log(JSON.stringify(audit(),null,2));
