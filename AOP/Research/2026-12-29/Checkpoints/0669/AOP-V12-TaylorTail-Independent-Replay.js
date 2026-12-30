/* Run Node: node AOP-V12-TaylorTail-Independent-Replay.js path/to/V12.js.
Only checks local polynomial positivity implementation, not complete cutoff DAG. */
const fs=require("fs");
const s=fs.readFileSync(process.argv[2],"utf8");
const run=eval("(()=>{"+s.replace(/if\(typeof process!==\"undefined\"&&Array\.isArray\(process\.argv\)&&process\.argv\.length>2\)\{[\s\S]*$/,"")+"\nreturn (p,strict)=>positiveTailBound(p.map(x=>Q(x[0],x[1])),strict).toString()})()");
let seed=482917; const rand=()=> (seed=(Math.imul(seed,1664525)+1013904223)>>>0);
const fact=n=>{let z=1n;for(let i=2;i<=n;i++)z*=BigInt(i);return z};
const comb=(n,k)=>fact(n)/(fact(k)*fact(n-k));
let checks=0;const evidence=[];
for(let t=0;t<160;t++){
 const degree=rand()%6+1,p=[];let denominator=1n;
 for(let i=0;i<=degree;i++){const den=rand()%13+1;denominator*=BigInt(den);p.push([i===degree?Number(rand()%9+1):Number(rand()%101)-50,den])}
 const strict=t%2===0,bound=BigInt(run(p,strict));
 const valid=M=>{for(let j=0;j<=degree;j++){let z=0n;for(let i=j;i<=degree;i++)z+=BigInt(p[i][0])*(denominator/BigInt(p[i][1]))*comb(i,j)*M**BigInt(i-j);if(z<0n||(strict&&j===0&&z===0n))return false}return true};
 if(!valid(bound)||bound>1n&&valid(bound-1n))throw Error(JSON.stringify({p,strict,bound:String(bound)}));
 for(const shift of [1n,7n,19n])if(!valid(bound+shift))throw Error("shift");
 checks++;evidence.push({p,strict,M:String(bound)})
}
console.log(JSON.stringify({source:"V12",seed:482917,checks,criterion:"independent common-denominator binomial expansion at M, predecessor and M+1,7,19; not whole compiler/global B",evidence},null,2));