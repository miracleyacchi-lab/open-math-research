"use strict";
const {rescue,leftovers}=require("./bounded-rescue.js");
const old=new Set(leftovers().map(q=>q.join(",")));
const result=[],counts={};
const bound=Number(process.argv[2]||8);
if(!Number.isInteger(bound)||bound<8||bound>12)throw Error("bound");
function keep(x){counts[x]=(counts[x]||0)+1}
for(let a=4;a<=26;a++)for(let b=Math.floor(3*a/2)+1;4*b<=bound*a;b++)for(let c=b+1;c<a+b-2;c++){
 const L=a+b-2,E=Math.floor(a*b*L/(L+c)),r=a*b-E;
 let t=Math.min(a-1,Math.floor(E/L));while(t<a-1&&(t+1)*(L-t)<=E)t++;
 let d=E-t*(L-t+1);
 if(t>=2&&(!d||t>=14&&d<=2*Math.floor(t*t/16)||a>=3*t&&t>=4&&E<=t*L)){keep("positive");continue}
 if(rescue(a,b,c,r)){keep("rescue");continue}
 if(old.has([a,b,c,r].join(","))){keep("old");continue}
 if(E>t*L&&t>=2){
  const J=(t+1)*L-E,R=L%J,q=Math.floor(L/J),W=t*(t-1);
  let u=(t+1)*c-r,v=c-u;
  if(v>=u*Math.ceil((L-J)/J)){keep("cyclic");continue}
  if(t>=6&&J-R<=q*W){keep("peeled");continue}
 }
 result.push([a,b,c,r]);
}
counts.projected=result.length;
console.error(JSON.stringify(counts));
console.log(JSON.stringify(result));
