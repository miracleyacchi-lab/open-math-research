import {readFileSync} from 'node:fs';
import {join} from 'node:path';
function replayCross(src){
 const records=[];
 const read=(s,key)=>{const m=s.match(new RegExp("\\b"+key+"\\s*:=\\s*#\\[([^\\]]*)\\]"));if(!m)throw Error("missing "+key);return m[1].trim()?m[1].split(",").map(t=>BigInt(t.trim())):[]};
 const mod=x=>Number((x%101n+101n)%101n);
 for(const m of src.matchAll(/private def d(\d+) : Data (\d+) (\d+) (\d+) (\d+) (\d+) := \{([\s\S]*?)\}\s*private def inv\1 : Array ℤ := #\[([\s\S]*?)\]/g)){
  const [id,b,c,r,s,e]=m.slice(1,7).map(Number),n=3*b*c;
  const [rx,ry,sx,sz,py,pz]=["rx","ry","sx","sz","py","pz"].map(k=>read(m[7],k));
  const inv=m[8].trim().split(",").map(x=>BigInt(x.trim()));
  if(r*c+s*b+3*e!==n||inv.length!==n*n)throw Error("shape "+id);
  function at(i,j){const h=Math.floor(i/(b*c)),k=Math.floor(i/c)%b,l=i%c;
   if(j<r*c){const a=Math.floor(j/c);return j%c===l?rx[3*a+h]*ry[b*a+k]:0n;}
   if(j<r*c+s*b){const v=j-r*c,a=Math.floor(v/b);return v%b===k?sx[3*a+h]*sz[c*a+l]:0n;}
   const v=j-r*c-s*b,a=Math.floor(v/3);return v%3===h?py[b*a+k]*pz[c*a+l]:0n;
  }
  let entries=0,nonzero=0;
  for(let i=0;i<n;i++){
   const row=Array.from({length:n},(_,j)=>at(i,j));
   nonzero+=row.filter(x=>x!==0n).length;
   for(let j=0;j<n;j++){let v=0n;for(let k=0;k<n;k++)if(row[k]!==0n)v+=row[k]*inv[k*n+j];if(mod(v)!==+(i===j))throw Error("inverse mismatch "+id+","+i+","+j);entries++;}
  }
  records.push({id,b,c,r,s,e,n,entries,nonzero});
 }
 return records;
}
const root=process.argv[2]||'.';
const rows=["ResearchVerification/Friedland/SatelliteCrossData0.lean","ResearchVerification/Friedland/SatelliteCrossData1.lean","ResearchVerification/Friedland/SatelliteCrossData2.lean","ResearchVerification/Friedland/SatelliteCrossData3.lean"].flatMap(p=>replayCross(readFileSync(join(root,p),'utf8'))).sort((a,b)=>a.id-b.id);
if(rows.length!==22)throw Error('coverage');
console.log(JSON.stringify(rows,null,2));
