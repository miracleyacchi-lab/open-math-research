"use strict";
const {leftovers,rescue}=require("./bounded-rescue.js");
const old = new Set(leftovers().map(row=>row.join(",")));
if(old.size!==80)throw Error("Unexpected input residue");
let filtered=0,unassigned=0,narrow=0,oldcount=0,more=[],narrowTrials=0;
for(let a=4;a<=436;a++)for(let b=a;b<=3*a;b++)for(let c=b+1;c<a+b-2;c++){
 const L=a+b-2,E=Math.floor(a*b*L/(L+c)),r=a*b-E;
 let t=Math.min(a-1,Math.floor(E/L));
 while(t<a-1&&(t+1)*(L-t)<=E)t++;
 const d=E-t*(L-t+1);
 if(t>=2&&(!d||t>=14&&d<=2*Math.floor(t*t/16)||a>=3*t&&t>=4&&E<=t*L))continue;
 filtered++;if(2*b<=3*a)narrowTrials++;
 if(rescue(a,b,c,r))continue;
 unassigned++;
 if(a>=27)throw Error("uncovered large format "+[a,b,c,r]);
 if(2*b>3*a)continue;
 narrow++;
 const row=[a,b,c,r];
 if(old.has(row.join(",")))oldcount++;
 else more.push(row);
}
console.error(JSON.stringify({filtered,unassigned,narrowTrials,narrow,oldcount,extra:more.length}));
if(more.length!==112)throw Error("unexpected new residue");
console.log(JSON.stringify(more));
