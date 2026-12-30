/* Minimize duplicate actual Q.1 ordered-pair obligations without changing
 * the already selected and arithmetically rejected mark count k. No rank
 * computation, no geometric acceptance implied. */
const fs=require('fs'),path=require('path'),dir=__dirname;
const base=process.env.H3_RESTORE_WORKSPACE||path.dirname(dir);
const forms=[...fs.readFileSync(path.join(base,'h3-dot-parent-restores/H3_V24_Direct1146/src/V24Widths1137.lean'),'utf8').matchAll(/^\s*\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\)[,\]]/gm)].map(m=>m.slice(1).map(Number));
if(forms.length!==296)throw Error('forms identity');
const X=JSON.parse(fs.readFileSync(path.join(dir,'FA-Q3R4-high-dispatch.json'))).filter(q=>q.tag==='table');
function actual(q,i){
 let [a,k,n,H,l,h,u,v]=forms[i];if(a!==q.a||k!==q.k)return null;
 const B=q.b-k*n,C=q.E-k*H;if(B<0||C<0)return null;
 const x=v*B-u*C,y=l*C-h*B;if(x<0||y<0)return null;
 const ts=[[n,H,1],[l,h,0],[u,v,0]],ns=[k,x,y],pairs=new Set;
 for(let j=0;j<3;j++)for(let z=0;z<3;z++){if(!ns[j]||!ns[z])continue;if(j!==z||ns[j]>=2)pairs.add([a,k,...ts[j],...ts[z],0].join(','));if(j===z)pairs.add([a,k,...ts[j],...ts[z],1].join(','))}
 return {i,x,y,pairs:[...pairs].sort()};
}
let options=X.map(q=>forms.map((_,i)=>i<(q.kind==='Q3'?200:296)?actual(q,i):null).filter(Boolean));
let current=X.map((q,j)=>options[j].find(v=>v.i===q.i));if(current.some(x=>!x))throw Error('original choice missing');
let cnt=new Map;function update(o,z){for(let p of o.pairs){let n=(cnt.get(p)||0)+z;if(n<0)throw Error('bad count');if(n===0)cnt.delete(p);else cnt.set(p,n)}}
current.forEach(o=>update(o,1));let original=cnt.size,originalRows=new Set(current.map(o=>o.i)).size;
let changes=0;
for(let round=0;round<40;round++){
 let prev=cnt.size;
 for(let i=0;i<X.length;i++){
   let o=current[i];update(o,-1);let cost=o.pairs.filter(x=>!cnt.has(x)).length,best=o;
   for(let v of options[i]){
      let z=v.pairs.filter(x=>!cnt.has(x)).length;if(z<cost){best=v;cost=z}
   }
   if(best!==o){changes++;current[i]=best;}update(current[i],1);
 }
 if(cnt.size===prev)break;
}
const selected=X.map((q,i)=>({a:q.a,b:q.b,c:q.c,r:q.r,E:q.E,k:q.k,tableIndex:current[i].i,row:forms[current[i].i],x:current[i].x,y:current[i].y,pairs:current[i].pairs}));
const pairs=[...cnt.keys()].sort().map(s=>s.split(',').map(Number));
const result={cases:X.length,originalRows,originalPairs:original,selectedRows:new Set(current.map(o=>o.i)).size,selectedPairs:pairs.length,changes,optionCount:options.reduce((n,x)=>n+x.length,0)};
fs.writeFileSync(path.join(dir,'FA-QR-local-cells.json'),JSON.stringify(selected));
fs.writeFileSync(path.join(dir,'FA-QR-local-pairs.json'),JSON.stringify(pairs));
fs.writeFileSync(path.join(dir,'FA-QR-local-plan-summary.json'),JSON.stringify(result,null,2));
console.log(result);
