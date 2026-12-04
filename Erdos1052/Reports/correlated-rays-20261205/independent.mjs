function audit(){
 const ck=(x)=>{if(!x)throw Error("assertion")},pow=(a,n)=>a**BigInt(n),mul=xs=>xs.reduce((a,b)=>a*b,1n),v2=n=>{n=n<0n?-n:n;ck(n!==0n);let i=0;while(n%2n===0n){n/=2n;i++}return i};
 let unsigned=[],signed=[],reverse=0;
 // Reverse divisibility search, independent of enumerating candidate products.
 for(let r=2;r<=5;r++)for(let h=1;h<=8;h++){
  let M=pow(2n,h);
  for(let A of [1n,3n,5n]){
   let max=pow(9n*A*M,r),N=max.toString(2).length+1;
   for(let n=1;n<=N;n++)for(let sign of [0,1,-1]){
    if(sign!==0&&(n<3||n%2===0))continue;
    let Q=pow(2n,n)+1n+(sign===0?0n:BigInt(sign)*pow(2n,(n+1)/2));
    if(Q>max||Q%pow(A,r)!==0n)continue;
    let target=Q/pow(A,r);
    if(target<=pow(2n*M,r))continue;
    for(let U=1n;U<M;U+=2n){
     reverse++;
     function dfs(rem,k,lo,arr){
      if(k===0){if(rem===1n){let Z=A*BigInt(arr.reduce((a,b)=>a+b,0)),s=v2(BigInt(r));ck(sign===0?M<=pow(2n,2*s)*Z:r===2?M<8n*Z:r===3?M<=Z*Z:M<=pow(2n,2*s)*Z);(sign===0?unsigned:signed).push([r,h,arr,Number(U),Number(A),n,sign]);}return;}
      for(let b=lo;b<=9;b++){let p=M*BigInt(b)-U;if(rem%p===0n)dfs(rem/p,k-1,b,[...arr,b]);}
     }
     dfs(target,r,3,[]);
    }
   }
  }
 }
 let modular=0,roots=0,coef=0;
 for(let r=2;r<=16;r++){let s=v2(BigInt(r));for(let h=s+2;h<=12;h++){
  let M=pow(2n,h),z=pow(2n,h-s);
  const modpow=(x,e,m)=>{let a=1n;x=(x%m+m)%m;for(let i=0;i<e;i++)a=a*x%m;return a};
  for(let V=1n;V<M;V+=2n){modular++;let actual=modpow(-V,r,M)===1n;let predicted=r%2===1?V===M-1n:V%z===1n||V%z===z-1n;ck(actual===predicted);
   if(actual){roots++;for(let A of [1n,3n,5n]){let VV=V+(A-1n)*M,delta=VV%z===1n?1n:-1n,k=(VV-delta)/z;ck(k>=0n&&k<=A*pow(2n,s));let B=Array.from({length:r},(_,i)=>pow(2n,s)*A*BigInt(3+i)-k);let sb=B.reduce((a,b)=>a+b,0n),Q=mul(B.map(b=>z*b-delta));ck((Q-1n-z*pow(-delta,r-1)*sb)%(z*z)===0n);if(z>sb)ck(v2(Q-1n)===h-s+v2(sb));coef++;}}
  }
 }}
 let conic=0,seed=1052n;function next(m){seed=(1664525n*seed+1013904223n)%4294967296n;return seed%BigInt(m)}
 for(let i=0;i<4000;i++){
  let l1=1n+next(19),l2=1n+next(19),b1=l1+1n+next(30),b2=l2+1n+next(30),D=pow(2n,1+Number(next(12))),x=next(Number(D)+1),J=pow(2n,1+Number(next(20))),e=next(2)===0n?1n:-1n;
  let P=(b1*D-l1*x)*(b2*D-l2*x),u=2n*l1*l2*x-(b1*l2+b2*l1)*D,d=(b1*l2-b2*l1)*D;
  let L=2n*J*J+2n*e*J+1n;
  ck(u*u-d*d===4n*l1*l2*P);
  ck((u*u-d*d)*L===4n*l1*l2*P*((1n+e*J)**2n+J*J));
  ck(d*d*L+4n*l1*l2*P*J*J>0n);conic++;
 }
 ck(unsigned.length===6&&signed.length===1);
 return {reverse_divisibility_cases:reverse,unsigned,signed,modular_candidates:modular,modular_roots:roots,independent_coefficient_cases:coef,conic_cross_products:conic};
}
console.log(JSON.stringify(audit(),null,2));
