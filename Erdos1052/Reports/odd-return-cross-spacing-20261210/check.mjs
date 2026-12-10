function replay(){
 const c={};function inc(k){c[k]=(c[k]??0)+1}
 function ok(x){if(!x)throw Error("arithmetic failure")}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function v(n,p){ok(n>0n);let j=0;while(n%p===0n){n/=p;j++}return j}
 for(let a=3;a<=201;a+=2)for(let k=2;k<a;k++){
   const A=2n**BigInt(a)+1n,Q=2n**BigInt(k)+1n,C=gcd(A,Q);
   if(k%2===0){ok(A%3n===0n&&C%3n!==0n);inc("odd_even_cut");continue}
   const g=gcd(BigInt(a),BigInt(k)),R=A/C;
   ok(C===2n**g+1n&&R%3n===BigInt(a)/g%3n);
   if(g===1n)ok(R%4n===3n);inc("odd_quotient")
 }
 for(const b of [2n,3n,5n,7n,11n,13n])for(let m=1;m<=20;m++)for(let k=0;k<=6*m;k++){
   const A=b**BigInt(m)+1n,Z=b**BigInt(k),T0=Z/A+1n,G=b**gcd(BigInt(m),BigInt(k))-1n;
   ok((T0-1n)%G===0n);
   for(let j=0;j<=24;j++){const T=T0+BigInt(j);ok(A*T-Z>(gcd(T,G)-1n)*A);inc("common_modulus")}
 }
 for(const [b,p,limit,step] of [[5n,2n,255,4],[2n,5n,199,2]]){
  const z=Array.from({length:201},(_,k)=>b**BigInt(k));
  for(let d=b===5n?3:1;d<=limit;d+=step){
    const w=z.map(x=>v(x+BigInt(d),p));
    for(let i=0;i<200;i++)for(let j=i+1;j<=200;j++)if(w[i]>w[j]&&w[j]>=(b===5n?2:1)){
       if(b===5n)ok(v(BigInt(j-i),2n)===w[j]-2);
       else ok((j-i)%4===0&&v(BigInt(j-i),5n)===w[j]-1);
       inc(b===5n?"five_spacing":"binary_spacing")
    }
  }
 }
 for(const b of [3n,7n,11n,19n,23n,43n,47n])for(let k=1;k<=5;k+=2)for(let N=k+1;N<=12;N+=2){
   const s=N-k,P=(b**BigInt(k)+1n)/2n,A=b**BigInt(N)+1n;
   if(2n*(b**BigInt(s)*P-1n)===A){ok(b===3n&&s===1);inc("one_row_equalities")}
   inc("one_row");
   if(v(b+1n,2n)!==3)continue;
   for(let B=2n;B*B<=P;B+=2n)if(P%B===0n)for(const B1 of [B,P/B]){
      const B2=P/B1;if(v(B1,2n)!==1||v(B2,2n)!==1)continue;
      for(let h=0;h<=s;h++){
       const U=b**BigInt(h),V=b**BigInt(s-h),p1=U*B1-1n;
       ok(2n*p1*(V*B2-1n)!==A);
       if(2n*(V*B2*p1-1n)===A){ok(h===s&&B2===(b**BigInt(s)-3n)/2n);inc("two_row_equalities")}
       inc("two_row")
      }
   }
 }
 return Object.fromEntries(Object.entries(c).sort(([a],[b])=>a.localeCompare(b)))
}
console.log(JSON.stringify(replay()));
