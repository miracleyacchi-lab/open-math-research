const pow=(a,n)=>BigInt(a)**BigInt(n);
const ok=b=>{if(!b)throw Error('certificate failed');};
const upper=(a,b,q,n,d)=>ok(pow(a,d)*pow(q,n)>pow(b,d));
upper(119,200,2,3,4);upper(3,10,5,3,4);
ok(8n*119n*100n===68n*7n*200n);
ok(8n*119n**3n*1000n<241n*7n*200n**3n);
// D at rational upper x,y; clear all denominators.
ok(1000n*(119n*200n*9n+119n**2n*30n)<272n*(200n**2n-119n**2n)*91n);
const a=680n,b=241n,c=272n,v=[100n,39n,27n,72n];
const rows=[a*v[0]+b*v[1]+c*v[3],a*v[2]+c*v[3],b*v[2]+c*v[3],b*v[0]+a*v[1]+c*v[3]];
rows.forEach((r,i)=>ok(50n*r<=49n*1000n*v[i]));
console.log('five matrix rows: 4 PASS');
upper(11,20,2,7,8);upper(1,4,5,7,8);upper(1,5,7,7,8);
ok(100n*(11n*20n*4n+11n**2n)*4n<99n*(20n**2n-11n**2n)*15n);
ok(100n*11n*20n*5n<99n*(20n**2n-11n**2n)*4n);
console.log('other single source alphabet: 2 PASS');
upper(253,500,2,63,64);upper(17,50,3,63,64);
const z=[2020,1962,2228,1357,2298,2306,1573,2193,1495,1966,1463,1000,1422,1443,1688].map(BigInt);
const den=(pow(500,12)-pow(253,12))*(pow(50,12)-pow(17,12));
for(let i=1;i<=3;i++)for(let j=1;j<=5;j++){
 let sum=0n;
 for(let h=1;h<=12;h++)for(let w=0;w<=11;w++){
  const m=pow(2,h)*pow(3,w),u=Number((m*BigInt(i)-1n)%5n),t=Number((m*BigInt(j)-1n)%7n);
  if(u>=1&&u<=3&&t>=1&&t<=5)sum+=pow(253,h)*pow(500,12-h)*pow(17,w)*pow(50,12-w)*z[(u-1)*5+t-1];
 }
 ok(50n*sum<=49n*den*z[(i-1)*5+j-1]);
}
ok(253n*50n<2n*(500n-253n)*(50n-17n));ok(1n*1000n+2n*2306n*50n<240n*1000n);
console.log('three matrix rows: 15 PASS');
let L=0n,T=0n;
for(let d=1n;d<=100n;d++)for(let j=0n;j<d;j++){L++;T+=d;ok((4n*T)**2n>=L**3n);}
console.log('distinct-leaf minimum-sum controls:',String(L),'PASS');
