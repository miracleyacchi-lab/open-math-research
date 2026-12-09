function replay(){
 const B=(x)=>BigInt(x); let single=0,multi=0,boundary=0,sharp=0;
 for(const b of [2n,3n,5n,7n])for(let g=2;g<=8;g++)for(let l=1;l<=9;l++){
   const M=b**B(l);
   for(let m of [1,2,4]){let U=1n,V=1n,S=1n,P=1n;
     for(let j=0;j<m;j++){const row=Array.from({length:g},(_,i)=>1n+M*B(1+j*g+i));
       const p=row.reduce((a,x)=>a*x,1n),s=row.reduce((a,x)=>a+x,0n);
       if((s**B(g)-B(g)**B(g)*p)%(M*M)!==0n)throw Error("group");single++;
       U*=row[0];V*=row[g-1];S*=s;P*=p;}
     if((U**B(g)-P)%M!==0n||(S**B(g)-B(g)**B(m*g)*P)%(M*M)!==0n||U**B(g-1)*V>P||S>B(g)**B(m)*V||P<M**B(m*(g-1)))throw Error("group product");multi++;
   }}
 for(let g=2;g<=8;g++)for(let s=5;s<=12;s++)for(let j=-4;j<=8;j++)for(let k=1n;k<=14n;k++)for(let e of [-1n,1n]){
  let p=k*2n**B(s)+e,a=(g+1)*s+j;
  let r=2n**B(Math.max(-j,0))*k**B(g+1)+2n**B(Math.max(j,0))*(-e)**B(g+1);
  if((2n**B(Math.max(-j,0))*k**B(g+1)*(2n**B(a)+1n)-r)%p!==0n)throw Error("remainder");boundary++;}
 for(let d=2;d<=250;d++){let x=2n**B(d),p=x+1n,q=x*x-x+1n;if(p*q!==x**3n+1n||(q-p)%(2n*x)!==0n||(q-p)%(4n*x)===0n)throw Error("sharp");sharp++;}
 return {single,multi,boundary,sharp,scope:"exact synthetic integer checks, not H2 witnesses"};
}
console.log(JSON.stringify(replay()));
