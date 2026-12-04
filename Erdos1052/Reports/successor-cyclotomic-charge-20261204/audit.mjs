// Reproduce with node audit.mjs. All arithmetic comparisons exact.
function audit(){
 const count={normalizationEndpoints:0,divisorQuotientIntervals:0,thirdSourceIdentities:0,primitiveNormalization:0,baseUnaryWitnesses:0,sourceObstructions:0,pathDivisibilities:0,exactPrimeTests:0,packetCounting:0};
 const check=(v,m)=>{if(!v)throw Error(m)};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 function F(a,b=1n){a=BigInt(a);b=BigInt(b);check(b>0n,"denominator");const g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>F(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
 const mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
 const sub=(a,b)=>F(a[0]*b[1]-a[1]*b[0],a[1]*b[1]);
 const inv=a=>F(a[1],a[0]);
 const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 const eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
 const pow=(a,n)=>n<0?pow(inv(a),-n):F(a[0]**BigInt(n),a[1]**BigInt(n));
 const one=F(1),P=n=>1n<<BigInt(n),f=(x,sg)=>add(add(one,mul(F(sg),x)),pow(x,2)),Q=(n,sg)=>P(2*n)+BigInt(sg)*P(n)+1n;
 function factors(n){let a=[];for(let p=2;p*p<=n;p++){if(n%p)continue;let k=0;while(n%p===0){n/=p;k++}a.push([p,k])}if(n>1)a.push([n,1]);return a}
 function divs(n){let a=[1];for(const[p,k]of factors(n)){let old=a;a=[];for(let j=0;j<=k;j++)for(let v of old)a.push(v*p**j)}return a.sort((a,b)=>a-b)}
 const mu=n=>factors(n).some(([p,j])=>j>1)?0:(factors(n).length%2?-1:1);
 const phi=n=>factors(n).reduce((a,[p])=>a/p*(p-1),n);
 const rad=n=>factors(n).reduce((a,[p])=>a*p,1);
 for(let b=3;b<=240;b++){
   const x=F(1,P(b)),S=mul(pow(x,5),inv(sub(one,pow(x,2))));
   check(lt(S,mul(F(1,2),pow(x,3))),"geometric tail");
   for(const sg of [-1,1])for(const e of [-1,1])for(const E of [sub(one,S),inv(sub(one,S))]){
     const v=mul(pow(f(x,sg),e),E);
     check(lt(sub(one,x),v)&&lt(v,F(4,3)),"primitive envelope");
     if(sg*e===1)check(lt(one,v),"positive leading");else check(lt(v,sub(one,mul(F(2,3),x))),"negative leading");
     count.normalizationEndpoints++;
   }
   for(const k of [5,7,11]){
     const y=pow(x,k);
     for(const sg of [-1,1]){
       const v=mul(f(y,sg),inv(f(x,sg)));
       check(lt(sub(one,x),v)&&lt(v,F(4,3)),"quotient envelope");
       if(sg===-1)check(lt(one,v),"minus quotient");else check(lt(v,sub(one,mul(F(2,3),x))),"plus quotient negative");
       count.divisorQuotientIntervals++;
     }
   }
 }
 for(const[n,sg]of [[3,1],[9,1],[27,1],[4,-1],[8,-1],[12,-1],[16,-1],[24,-1],[32,-1]]){
   for(let u=1;u<=81;u+=2){
     if(u%3===0)continue;
     const ds=divs(u),packets=[];
     for(const d of ds){
       let T=one,normalized=one;
       for(const v of divs(d)){
         const e=mu(d/v);if(!e)continue;const q=Q(n*v,sg);
         T=mul(T,pow(F(q),e));normalized=mul(normalized,pow(f(F(1,P(n*v)),sg),e));
         check(Q(n*u,sg)%q===0n,"subsource divisibility");
       }
       check(T[1]===1n&&T[0]>1n,"primitive integer");
       check(eq(normalized,F(T[0],P(2*n*phi(d)))),"degree normalization");
       const b=n*d/rad(d),x=F(1,P(b));
       check(lt(sub(one,x),normalized)&&lt(normalized,F(4,3)),"actual normalization range");
       // For repeated divisors, the leading sign is mu(rad(d)), not mu(d).
       if(sg*mu(rad(d))===1)check(lt(one,normalized),"actual sign");
       else check(lt(normalized,sub(one,mul(F(2,3),x))),"actual negative");
       packets.push(T[0]);count.primitiveNormalization++;
     }
     check(packets.reduce((a,b)=>a*b,1n)===Q(n*u,sg),"complete packet partition");count.thirdSourceIdentities++;
   }
 }
 for(let r=2;r<=9;r++)for(let k=0;k<=5;k++){
   const n=2**r*3**k;
   let witness=0;for(let i=1;i<=Math.min(n,10);i++)if((P(i)*(P(n%10)-1n)+1n)%11n===0n){witness=i;break}
   check(witness>0,"pure minus unary obstruction");count.baseUnaryWitnesses++;
 }
 const rows=[
 {sign:1,r:0,k:0,path:[7],kind:"locked-root",lockedParent:13},
 {sign:1,r:0,k:1,path:[73],kind:"locked-root",lockedParent:1459,branch:"1951"},
 {sign:1,r:0,k:2,path:[262657,11,3],kind:"double-three"},
 {sign:1,r:0,k:3,path:[2593,1297,11,3],kind:"double-three"},
 {sign:-1,r:2,k:0,path:[241],kind:"square",square:11},
 {sign:-1,r:2,k:1,path:[433,7],kind:"locked-child",lockedParent:13},
 {sign:-1,r:2,k:2,path:[33975937,31],kind:"locked-child",lockedParent:61},
 {sign:-1,r:2,k:3,path:[1297,11,3],kind:"double-three"},
 {sign:-1,r:2,k:4,path:[26232337,11,3],kind:"double-three"},
 {sign:-1,r:3,k:0,path:[97],kind:"square",square:7},
 {sign:-1,r:3,k:1,path:[577],kind:"square",square:17},
 {sign:-1,r:3,k:3,path:[10369,17,3],kind:"double-three"},
 {sign:-1,r:4,k:0,path:[193,97],kind:"square",square:7},
 {sign:-1,r:4,k:1,path:[1153,577],kind:"square",square:17},
 {sign:-1,r:5,k:1,path:[3457,7],kind:"locked-child",lockedParent:13},
 {sign:-1,r:6,k:0,path:[769,7],kind:"locked-child",lockedParent:13},
 {sign:-1,r:6,k:1,path:[17047297,2287,11,3],kind:"double-three"},
 {sign:-1,r:7,k:1,path:[18433,13],kind:"locked-child",lockedParent:103}
 ];
 function prime(p){p=BigInt(p);if(p<2n)return false;for(let q=2n;q*q<=p;q+=(q===2n?1n:2n))if(p%q===0n)return false;return true}
 for(const row of rows){
   const n=2**row.r*3**row.k,path=row.path,p=BigInt(path[0]);
   for(const q of path){check(prime(q),"prime path");count.exactPrimeTests++}
   check(Q(n,row.sign)%p===0n,"base factor witness "+n);
   for(let i=0;i+1<path.length;i++){check((path[i]+1)%path[i+1]===0,"child");count.pathDivisibilities++}
   if(row.kind==="square"){check(prime(row.square)&&row.square!==2&&row.square!==5,"ordinary square");count.exactPrimeTests++;check((path.at(-1)+1)%(row.square**2)===0,"repeated factor")}
   if(row.kind==="locked-child")check((row.lockedParent+1)%path.at(-1)===0&&row.lockedParent!==path.at(-2),"different locked parent");
   if(row.kind==="locked-root")check((row.lockedParent+1)%path[0]===0&&P(41)-P(21)+1n>BigInt(row.lockedParent),"locked parent not B_s");
   if(row.kind==="double-three")check(path.at(-1)===3,"3 collision");
   count.sourceObstructions++;
 }
 for(let u=1;u<=2000;u+=2){
   if(u%3===0)continue;
   const ds=divs(u),z=new Set();
   for(const d of ds)if(d>1&&mu(rad(d))===1)z.add(d/rad(d));
   check(z.size<=divs(u/rad(u)).length,"pure exception count");
   const om=factors(u).reduce((a,[p,k])=>a+k,0);
   check(1+om<=ds.length,"prime power count");
   if(factors(u).length<=1)check(z.size===0,"no pure for prime power");
   if(rad(u)===u)check(z.size<=1,"squarefree");
   count.packetCounting++;
 }
 return {status:"SUCCESSOR_PACKET_EXACT_CHECKS_PASSED",counts:count,sourceObstructions:rows,scope:"Exact finite arithmetic controls. The universal inequalities and charge assertions require the separate proof; no actual H2 solution is asserted."};
}
console.log(JSON.stringify(audit(),null,2));
