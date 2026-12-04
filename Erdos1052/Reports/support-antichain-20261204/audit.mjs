// Exact BigInt regression checks. Run: node audit.mjs
function audit(){
 const counts={signed:0,smallExponent:0,bridge:0,largeExponentEndpoints:0,integerGrid:0,pureMinus:0,spacing:0,spacingAdmissible:0,known:0};
 const check=(x,label)=>{if(!x)throw Error(label)};
 const pow2=n=>2n**BigInt(n);
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const half=(s,sgn)=>pow2(s)+BigInt(sgn)*pow2((s+1)/2)+1n;
 for(let s=1;s<=601;s+=2){
   let p=half(s,1),q=half(s,-1);
   check(p*q===pow2(2*s)+1n&&gcd(p,q)===1n,"signed");
   if(s%5!==0)check((p*q)%5n===0n&&(p*q)%25n!==0n,"source five");
   counts.signed++;
 }
 for(let a=6;a<=1002;a+=4){
   const A=pow2(a),Z=pow2(a/2);
   check(half(a-1,1)<A,"small half");counts.smallExponent++;
   check(half(a+1,-1)>A+1n&&4n*(A+1n)<5n*A,"bridge");
   counts.bridge++;
   for(let k=0;k<40;k++){
     let t=a+3+2*k,D=pow2(t);
     for(let sign of [-1,1]){
       let Q=half(t,sign);
       check(Z*abs(Q-D)<D,"endpoint F=1");
       check(Z*abs(Q*(A+1n)-D*A)<D*A,"endpoint F=1+1/A");
       counts.largeExponentEndpoints+=2;
     }
   }
   for(let d=1;d<a;d++){
     const D=pow2(Math.min(d,a-d));
     check(D<=Z&&D%2n===0n,"integer grid radius");
     counts.integerGrid++;
   }
 }
 for(let m=3;m<=1000;m++){
   const x=pow2(m),Q=2n*x*(x-1n)+1n;
   if(Q%5n===0n)continue;
   if(m%4===3){
     check((x*x-x+1n)%3n===0n&&x*x-x+1n>3n,"minus 3");
   }else{
     check(m%4===0,"minus mod 5");
     if(m%5===0){
       let y=pow2(m/5),f=y*y-y+1n,q=x*x-x+1n;
       check(f>1n&&q>f&&q%f===0n,"minus factor");
     }else{
       let j=({4:1,8:4,12:5,16:4})[m%20];
       check(Number.isInteger(j)&&j<m,"minus index");
       for(let i=0;i<=j;i++){
         let q=pow2(m-i)*(x-1n)+1n;
         check(q%2n===1n&&q%5n!==0n,"minus chain");
         if(i===j)check(q>11n&&q%11n===0n,"minus 11");
       }
     }
   }
   counts.pureMinus++;
 }
 // Abstract transfer-ratio comparisons, not claimed actual solution pairs.
 const P5=Array.from({length:577},(_,i)=>5n**BigInt(i));
 const Y=P5.map(v=>v.toString(2).length-1);
 let signs={positive:0,negative:0};
 for(let X=1;X<=64;X++){
   const a=Y[X]+1,e=X,A=pow2(a),E=P5[e];
   for(let d=1;d<=512;d++){
     let j=Y[X+d]-Y[X],p=P5[d],q=pow2(j);
     check(j>=2*d&&j<=3*d&&p!==q,"transfer floor");
     counts.spacing++;
     if(p*(A+1n)<=q*A||p*E>=q*(E+1n))continue;
     counts.spacingAdmissible++;
     if(p>q){check(d>e&&d>X,"positive spacing");signs.positive++}
     else{check(p>A&&j>a&&d>X,"negative spacing");signs.negative++}
   }
 }
 const known=[
 {n:60,a:2,e:1,P:[3],D2:[]},
 {n:87360,a:6,e:1,P:[3,7,13],D2:[7,13]}
 ];
 const val5=n=>{let w=0;while(n%5===0){w++;n/=5}return w};
 for(let r of known){
   const A=pow2(r.a),E=5n**BigInt(r.e);
   let prod=xs=>xs.reduce((a,b)=>a*b,1n);
   check(A*E*prod(r.P.map(BigInt))===BigInt(r.n),"known n");
   check((A+1n)*(E+1n)*prod(r.P.map(p=>BigInt(p+1)))===2n*BigInt(r.n),"known E");
   r.X=val5(Number(A+1n))+r.D2.reduce((s,p)=>s+val5(p+1),0);
   counts.known++;
 }
 check(known[0].X===known[1].X&&known[0].a===2&&known[0].D2.every(p=>known[1].D2.includes(p)),"exception");
 return {status:"EXACT_ARITHMETIC_CHECKS_PASSED",counts,signs,known,scope:"Finite arithmetic controls; not an enumeration of H2 solutions or a proof of universal statements."}
}
console.log(JSON.stringify(audit(),null,2));
