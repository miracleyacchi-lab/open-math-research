function arithmeticReplay(){
 const budget=(m,h)=>{const a=h*(2n*m-h)+4n,b=h*(2n*(m-1n)-h)+2n*(m-1n);return a>b?a:b};
 const ceil=(a,b)=>(a+b-1n)/b;
 const stats={far:0,near:0,minFarSlack:null,minNearSlack:null};
 for(let a=27n;a<=151n;a+=2n){
  for(let m=2n*a;m<=2n*a+400n;m++){
   const r=ceil(6n*a*m-10n*m-45n,15n),E=r-m,B=budget(m,8n),slack=2n*E-B;
   if(B!==18n*m-82n||E<2n*m-1n||slack<0n||r<3n*m+2n)throw Error("far "+a+","+m);
   stats.far++; if(stats.minFarSlack===null||slack<stats.minFarSlack)stats.minFarSlack=slack;
  }
  if(a>=39n)for(let m=a;m<2n*a;m++){
   const r=ceil(2n*a*m-3n*m-24n,6n),E=r-m,B=budget(m,10n),slack=2n*E-B;
   if(B!==22n*m-122n||E<2n*m-1n||slack<0n||r<3n*m+2n)throw Error("near "+a+","+m);
   stats.near++; if(stats.minNearSlack===null||slack<stats.minNearSlack)stats.minNearSlack=slack;
  }
 }
 return {...stats,minFarSlack:String(stats.minFarSlack),minNearSlack:String(stats.minNearSlack)};
}
console.log(JSON.stringify(arithmeticReplay(),null,2));
