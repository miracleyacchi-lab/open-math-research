// Node.js reproduction of the independently rounded BigInt checks on the
// fifteen previous mandatory-core certificates. Run from any directory with
// the existing global-followup certificate JSON as argv[2].
const fs = require('node:fs');
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8")), B=100000,D=10000000000n;
const spf=Array.from({length:B+2},(_,i)=>i);
for(let i=2;i*i<=B+1;i++)if(spf[i]===i)for(let j=i*i;j<=B+1;j+=i)if(spf[j]===j)spf[j]=i;
const G=new Map(),ch=new Map();
for(let p=3;p<=B;p+=2){
 if(spf[p]!==p||p===5||(p!==3&&p%3!==1))continue;
 let n=p+1,children=[],good=true;const closure=new Set([p]);
 while(n>1){let q=spf[n],k=0;while(n%q===0){k++;n/=q;}if(q===2||q===5)continue;
  if(k!==1||!G.has(q)||q===3||[...G.get(q)].some(z=>closure.has(z))){good=false;break}
  for(const z of G.get(q))closure.add(z);children.push(q);
 }
 if(good){G.set(p,closure);ch.set(p,children);}
}
const ceil=(a,b)=>(a+b-1n)/b;const weight=new Map();
for(const p of G.keys()){let w=0n;for(let i=1;i<=13;i++){let b=BigInt(i)*BigInt(p)**BigInt(i);w+=(i%2?ceil(D,b):-(D/b))}weight.set(p,w);}
let tail=0n;
for(let h=1;h<=40;h++)for(let w=0;w<=20;w++){const m=2n**BigInt(h)*5n**BigInt(w);if((h+w)%2===1&&m>BigInt(B))tail+=ceil(4n*D,m);}
tail+=ceil(5n*D,2n**40n)+ceil(D,5n**20n);
let lower=0n;for(let j=0;j<12;j++)lower+=2n*D/(BigInt(2*j+1)*3n**BigInt(2*j+1));
lower-=ceil(D,2n**14n)+ceil(D,5n**41n);
const needed=new Set([7,13,19,31,37,61,73,79,103,127,157,199,313,397,499]);const checks=[];
for(const row of data.cases){
 if(row.b!=null||row.B!==B||row.forbid.length!==1||!needed.has(row.forbid[0]))continue;
 const r=row.forbid[0],allowed=new Set([...G.keys()].filter(p=>!G.get(p).has(r))),Y=row.dual;
 if(allowed.size!==row.eligible)throw Error("eligible mismatch");
 if(!Object.entries(Y).every(([p,y])=>allowed.has(Number(p))&&Number.isSafeInteger(y)&&y>=0))throw Error("invalid dual");
 let total=0n;
 for(const p of allowed){const cs=ch.get(p);if(cs.some(q=>!allowed.has(q)||q===3))throw Error("closure mismatch");
  const c=weight.get(p)+2n*D/BigInt(B)*BigInt(Number(p!==3)-cs.length)+BigInt(Y[p]||0)-cs.reduce((t,q)=>t+BigInt(Y[q]||0),0n);
  total+=p===3?c:(c>0n?c:0n)
 }
 const bound=total+tail;if(!(bound<lower))throw Error("not certified");
 checks.push({forbidden:r,eligible:allowed.size,scaledUpper:String(bound),scaledLower:String(lower),margin:String(lower-bound)});
}
if(checks.length!==needed.size)throw Error("coverage");
const bytes=fs.readFileSync(process.argv[2]),header=Buffer.from("blob "+bytes.length+"\0");
const certificateBlob=require("node:crypto").createHash("sha1").update(header).update(bytes).digest("hex");
if(certificateBlob!=="20d04d24729a59bb04c03627673379fa838cdbdc")throw Error("certificate blob mismatch");
console.log(JSON.stringify({certificateBlob,scale:String(D),tail:String(tail),checks},null,2));
