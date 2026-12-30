/* Revalidate raw local A2 flow without invoking optimizer. Node: node this.js certificate.json */
const fs=require("fs"),o=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const t=+o.t,P=+o.P,s=BigInt(o.s),E=BigInt(o.E),h=BigInt(o.h),G=BigInt(o.G),a=BigInt(o.a0);
const degree=Array(t+1).fill(0n),groups=new Map;let total=0n,active=0n;
for(const p of o.pools){if(groups.has(p.id))throw Error("duplicate");const eligible=new Set();for(let i=0;i<P-p.kind;i++)eligible.add((p.start+i)%t);if(p.kind===1)eligible.add(t);if(eligible.size!==P||p.chosen.length!==P||p.chosen.some(x=>!eligible.has(x)))throw Error("support");const mult=BigInt(p.mult);if(mult<=0n)throw Error("mult");groups.set(p.id,{eligible,mult});total+=mult;if(p.kind)active+=mult;for(const j of eligible)degree[j]+=mult}
const eff=o.effective.map(BigInt),rem=degree.map((d,j)=>eff[j]-s*d);if(eff.reduce((a,b)=>a+b)!==h*s*BigInt(P)||eff.some((x,j)=>x<0n||x>(j===t?BigInt(o.e):E)))throw Error("effective");
if(total!==h-G||active!==a||degree.some((x,j)=>x!==BigInt(o.degrees[j]))||rem.some((r,j)=>r<0n||r>G*s||r!==BigInt(o.residuals[j]))||rem.reduce((a,b)=>a+b)!==s*G*BigInt(P))throw Error("degree/resid");
const B=E-rem.reduce((a,b)=>a+b);if(B<0n||B!==BigInt(o.bulk))throw Error("bulk");
let count=0,totalFlow=0n;const donors=new Set;
for(const f of o.flows){const j=f.donor;if(!Number.isInteger(j)||j<0||j>t||donors.has(j))throw Error("donor");donors.add(j);const demand=degree[j]*s>B?degree[j]*s-B:0n;let got=0n;const srcCap=Array(t+1).fill(0n),poolCap=new Map;
for(const e of f.edges){const z=groups.get(e.pool),v=BigInt(e.amount);if(!z||!Number.isInteger(e.color)||e.color<0||e.color>t||e.color===j||!z.eligible.has(j)||z.eligible.has(e.color)||v<=0n)throw Error("edge");srcCap[e.color]+=v;poolCap.set(e.pool,(poolCap.get(e.pool)||0n)+v);got+=v;count++}
if(got!==demand||srcCap.some((v,j)=>v>rem[j])||[...poolCap].some(([p,v])=>v>groups.get(p).mult*s))throw Error("capacity");totalFlow+=got}
if(donors.size!==t+1)throw Error("donor missing");
console.log(JSON.stringify({groups:groups.size,donors:donors.size,edges:count,totalFlow:String(totalFlow),residual:String(rem.reduce((a,b)=>a+b)),result:"PASS independent raw integer row/coordinate capacities and exact eligibility, local conditional example only"},null,2));