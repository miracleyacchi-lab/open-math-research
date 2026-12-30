/*
Actual PartMono2039/PartAxisMono2039 (strict+independent K passed by FA lead).
This file only plans source reuse; every new source requires its own accepted Part.
The current numerical q5 candidate is tracked as NOT accepted.
*/
const fs=require('fs'),path=require('path'),dir=__dirname;
const hs=new Set(JSON.parse(fs.readFileSync(path.join(dir,'FA-hard-survivors.json'))).map(v=>v.slice(0,4).join(',')));
const plans=JSON.parse(fs.readFileSync(path.join(dir,'FA-Part-plan.json'))).filter(p=>hs.has(p.v.slice(0,4).join(',')));
if(plans.length!==hs.size)throw Error('hard/plan key mismatch');
const groups=new Map();let pieceKeys=0,occ=0,counts={};const K=(a,b,k,q)=>[a,b,k,q].join(',');
for(let p of plans){
 const [a,b,c,r]=p.v;counts[p.qmax]=(counts[p.qmax]||0)+1;
 for(let [key,num]of p.parts){
  const [a0,b0,k,q]=key.split(',').map(Number);if(a0!==a||b0!==b)throw Error('part key mismatch');
  if(!groups.has(key))groups.set(key,{a,b,q,k,r,formats:new Set(),requests:0,tag:'new'});
  let g=groups.get(key);g.r=Math.min(g.r,r);g.formats.add([a,b,c,r].join(','));g.requests+=num;pieceKeys++;occ+=num;
 }
}
const gg=[...groups.values()];
const existing=[
 [14,19,143,20,15,'Twig20r665.paid'],
 [14,19,143,123,92,'Twig123r7980.paid'],
 [15,15,122,26,19,'Leg26r1350.paid'],
 [15,15,122,48,35,'Leg48r2700.paid'],
 [19,21,212,20,16,'Stem20r1197.paid'],
 [19,21,212,64,51,'Stem64r4788.paid'],
].map(([a,b,r,n,k,source])=>({a,b,r,k,q:n-k,tag:source,requests:0,formats:new Set()}));
const candidate={a:13,b:14,r:107,k:10,q:5,tag:'numeric_candidate_not_accepted',requests:0,formats:new Set()};
const dom=(a,b)=>a.a>=b.a&&a.b>=b.b&&a.r<=b.r&&a.k<=b.k&&a.q>=b.q;
let potential=gg.filter(x=>dom(candidate,x)),potentialF=new Set();for(let x of potential)for(let p of x.formats)potentialF.add(p);
const already=gg.filter(x=>existing.some(p=>dom(p,x))),alreadyF=new Set();for(let x of already)for(let p of x.formats)alreadyF.add(p);
// Process sources by r then dominance-compatible axes, q, k ordering.  Every
// kept earlier source dominates all later keys in its rectangular downset.
let order=[...gg,...existing].sort((a,b)=>a.r-b.r||b.a-a.a||b.b-a.b||b.q-a.q||a.k-b.k||(a.tag==='new')-(b.tag==='new'));
let aMin=13,bMin=13,qMax=Math.max(...order.map(x=>x.q));
const A=24-aMin+1,B=64-bMin+1,Q=qMax+1,N=A*B*Q;
let bestk=new Int32Array(N).fill(1000000000),bestid=new Int32Array(N).fill(-1),kept=[],map=[],usage=new Map();
const idx=(a,b,q)=>((a-aMin)*B+b-bMin)*Q+q;
for(let x of order){
 const index=idx(x.a,x.b,x.q),old=bestid[index];
 // Do not lose accepted existing source provenance when covered by new source.
 let source;
 if(x.tag!=='new'){
  // Insert existing source even if its target is currently dominated.
  source=x;
 }else if(old>=0&&bestk[index]<=x.k){
  source=kept[old];if(!dom(source,x))throw Error('bad dominance');
 }else source=x;
 if(source===x){
  const i=kept.length;kept.push(x);
  for(let a=aMin;a<=x.a;a++)for(let b=Math.max(a,bMin);b<=x.b;b++)for(let q=1;q<=x.q;q++){
    const p=idx(a,b,q);
    if(x.k<bestk[p]||x.k===bestk[p]&&x.tag!=='new'){bestk[p]=x.k;bestid[p]=i;}
  }
 }
 if(x.tag==='new'){
  // Prefer existing directly known source if it meets the gate.
  const known=existing.find(p=>dom(p,x));if(known)source=known;
  let key=source.tag==='new'?K(source.a,source.b,source.k,source.q)+','+source.r:source.tag;
  if(!usage.has(key))usage.set(key,{source,formats:new Set(),requests:0,groups:0});
  const u=usage.get(key);u.requests+=x.requests;u.groups++;for(let p of x.formats)u.formats.add(p);
  map.push({target:[x.a,x.b,x.r,x.k,x.q],source:[source.a,source.b,source.r,source.k,source.q],tag:source.tag,formats:x.formats.size,requests:x.requests});
 }
}
let priorities=[...usage.values()].map(u=>({a:u.source.a,b:u.source.b,r:u.source.r,k:u.source.k,q:u.source.q,n:u.source.k+u.source.q,tag:u.source.tag,D:u.source.a*u.source.b*u.source.q,requests:u.requests,groups:u.groups,formats:u.formats.size})).sort((a,b)=>b.formats/b.D-a.formats/a.D||b.formats-a.formats||a.D-b.D);
const summary={formatHardCandidates:plans.length,rankSpecificPartKeys:pieceKeys,partOccurrences:occ,rMonotoneKeys:gg.length,axisRAndQKNewPareto:kept.filter(x=>x.tag==='new').length,existingPartSourceKeys:already.length,existingPartSourceFormats:alreadyF.size,candidateUnacceptedPartPotentialGroups:potential.length,candidateUnacceptedPartPotentialFormats:potentialF.size,qmaxHistogram:counts,top20:priorities.slice(0,20)};
fs.writeFileSync(path.join(dir,'FA-Part-Axes-reuse.json'),JSON.stringify(map));
fs.writeFileSync(path.join(dir,'FA-Part-Axes-priority.tsv'),'a\tb\tr0\tn\tk\tq\tD\trequests\tgroups\tformats\tsource\n'+priorities.map(x=>[x.a,x.b,x.r,x.n,x.k,x.q,x.D,x.requests,x.groups,x.formats,x.tag].join('\t')).join('\n')+'\n');
console.log(JSON.stringify(summary,null,2));
