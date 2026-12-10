function checkCost(){
 let cases=0,minimum=null;
 for(let g=2;g<=12;g++)for(let h=0;h<=g;h++)for(let q=0;q<=h;q++)for(let s=q;s<=g;s++){
  if(s-q>g-h)continue;
  for(let N=2*g-1;N<=2*g+3;N++)for(let p=g+1;p<=2*g+2;p++){
   const K=7,m=Math.max(N,p)+(h%3),n=N+(s%3);
   if(q*p>h*m||h+1>n)throw Error("truncation");
   const cost=K+q*h+h*m-q*p+(s-q)*q+(g-h-(s-q))*h+(g-h)*(m-N)+s*(n-h)+(g-s)*(n-(h+1));
   const slack=K+g*(m+n)-g*(g+1)-cost;
   if(slack<0)throw Error("cost counterexample");
   cases++;if(minimum===null||slack<minimum)minimum=slack;
  }
 }
 return {cases,minimum,scope:"2<=g<=12, admissible h,q,s, N in [2g-1,2g+3], p in [g+1,2g+2], fixed representative m,n,K"};
}
console.log(JSON.stringify(checkCost(),null,2));
