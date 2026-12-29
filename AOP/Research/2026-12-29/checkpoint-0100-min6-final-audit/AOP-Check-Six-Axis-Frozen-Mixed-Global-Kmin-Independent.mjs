// Independent supplementary audit; no change to original coverage source.
// node AOP-Check-Six-Axis-Frozen-Mixed-Global-Kmin-Independent.mjs ORIGINAL_COVERAGE.mjs
import {readFileSync} from "node:fs";
const source=readFileSync(process.argv[2],"utf8");
const check=Function("source","const start=source.indexOf(\"const mixedFixtures=\")+\"const mixedFixtures=\".length;\nconst end=source.indexOf(\";\\nconst banded\",start);\nconst fixtures=JSON.parse(source.slice(start,end));\nconst checked=new Set(), bad=[];let hasD1=0;\nfor(const item of fixtures){\n const [a,b,c,r,E]=item.z, y=item.y, m=Math.floor(r/6),h=r%6;\n const M=Array.from({length:6},(_,i)=>m+Math.floor((i+1)*h/6)-Math.floor(i*h/6));\n const K=M.map(x=>b-x), d=M.map((x,i)=>x+M[(i+1)%6]-b), Kmin=Math.min(...K);\n const q=y.map((z,i)=>Math.floor(z/d[i])),p=y.map((z,i)=>M[i]-q[i]-(z%d[i]!==0?1:0));\n const key=b+\":\"+c;\n if(a!==6||r!==Math.floor(6*b*c/(b+c+4))||E!==6*b-r||checked.has(key)||y.length!==6||y.some(z=>!Number.isInteger(z)||z<0)||d.some(z=>z<1)||p.some((z,i)=>z<d[i]+1||z>Kmin)||q.some((z,i)=>z<d[i]+1||z>Kmin))bad.push({key,p,q,d,Kmin});\n checked.add(key);if(d.some(z=>z===1))hasD1++;\n}\nreturn {fixtureCount:fixtures.length,distinctFormats:checked.size,withD1:hasD1,violations:bad};");
const result=check(source);
if(result.fixtureCount!==135||result.distinctFormats!==135||result.withD1!==107||result.violations.length)throw Error(JSON.stringify(result));
console.log(JSON.stringify(result));
