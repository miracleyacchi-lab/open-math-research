
/* Jumped Pareto frontier for a fixed first dimension a>=4 and literal FLOOR r,
   sorted strict balanced a<=b<c<=(a-1)(b-1).
   Returns all coordinatewise minimal shapes of that actual rank plateau.
   Only uses integer arithmetic; it does not prove rank. */
function floorRankFrontier(a0,r0){
 const a=BigInt(a0),r=BigInt(r0);if(a<4n||r<1n)throw Error("a>=4,r>=1");
 let b=max(a,r/a+1n),bHi=3n*(r+1n)/a,out=[];
 while(b<=bHi){
   const k=ceilInt(r*(a+b-2n),a*b-r);
   if(k<=b+1n){
      const c=b+1n;if(c<=(a-1n)*(b-1n)&&a*b*c/(a+b+c-2n)===r){
        if(!out.some(p=>BigInt(p.b)<=b&&BigInt(p.c)<=c))out.push({a:String(a),b:String(b),c:String(c),r:String(r)});
      }
      break;
   }
   const den=a*(k-1n)-r;
   const next=den>0n?ceilInt(r*(a-2n+k-1n),den):bHi+1n;
   if(next<=b)throw Error("nonincreasing jump");
   const end=min(bHi,min(next-1n,k-1n));
   const first=max(b,ceilInt(k,a-1n)+1n);
   if(first<=end&&a*first*k/(a+first+k-2n)===r){
     if(!out.some(p=>BigInt(p.b)<=first&&BigInt(p.c)<=k))out.push({a:String(a),b:String(first),c:String(k),r:String(r)});
   }
   if(end===k-1n||end===bHi)break;
   b=next;
 }
 return out;
}
