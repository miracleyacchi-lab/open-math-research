/*
Read-only source census. NOT Lean proof, NOT exact residual count.
Positive witnesses for candidate paid exclusions and raw AST tri-valued outputs
must be certified by actual Lean clauses before using any as deduction.
The arithmetic window/tail/rate formula is literal from the existing definitions.
*/
const fs=require('fs'), path=require('path');
const base=process.env.H3_RESTORE_WORKSPACE || path.resolve(__dirname,'..');
const parent=base+'/h3-dot-parent-restores/H3_V24_Direct1189';
const folder=__dirname;
const tri=require('./TriEvalFA.js');
const raw=fs.readFileSync(path.join(base,'h3-dot-fb-window','CandidateR2.js'),'utf8');
const f=new Function(raw.slice(0,raw.indexOf('const rows319='))+'\nreturn f;')();
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
const key=v=>v.slice(0,4).join(',');
const known=new Map(), mention=new Map();
const add=(db,k,v)=> {const s=key(k); if(!db.has(s))db.set(s,v)};
for (const n of fs.readdirSync(parent+'/src').filter(n=>/^R5[AB][0-9]+\.lean$/.test(n))){
 const s=fs.readFileSync(parent+'/src/'+n,'utf8');
 for (let m of s.matchAll(/\(\((\d+),(\d+),(\d+),(\d+),(\d+)\),([^\r\n]+)/g)) {
  const v=m.slice(1,6).map(Number);add(known,v,'R5Roster:'+n+':'+m[6]);
 }
}
const r5N=known.size;if(r5N!==2467)throw Error('R5 original roster mismatch:'+r5N);
const jdirect=base+'/h3-dot-base-recovery/sources38/PaperPackage38/references/JDirect.lean';
const vd=fs.readFileSync(jdirect,'utf8').split('def Verified :')[1].split('def checkedJ')[0];
for(let m of vd.matchAll(/\(\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g))add(known,m.slice(1).map(Number),'JDirect.direct28');
function files(d){return fs.readdirSync(d,{withFileTypes:true}).flatMap(x=>x.isDirectory()?files(path.join(d,x.name)):x.name.endsWith('.lean')?[path.join(d,x.name)]:[])}
for(let d of [base+'/h3-dot-base-recovery/sources38/PaperPackage38',base+'/h3-dot-parent-restores',base+'/h3-dot-2039/friedland/h3/recovery-20261230/U2-2039/unpacked/src'])for(let p of files(d))for(let m of fs.readFileSync(p,'utf8').matchAll(/GridSpan\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)/g)){let v=m.slice(1).map(Number);if(v[0]>=13&&v[0]<=24&&v[0]<=v[1]&&v[1]<=64)add(mention,v,p)}
const casesFA=tri.val('Reduced40.casesFA49'),donor108=tri.val('Donor108.table');
const trans=(x)=>x.map(v=>[v[0],...v[1]].map(Number).join(','));
const casesFAset=new Set(trans(casesFA)), donor108set=new Set(trans(donor108));
function rateA(a,b){let v=Math.floor(10*b/a);return v>=35?299:v>=30?277:v>=22?263:v>=20?255:v>=18?250:v>=15?230:v>=12?212:181}
const cnt={},stages=[],candidates=[];function count(s){cnt[s]=(cnt[s]||0)+1}
function row(v,s,w=''){count(s);stages.push(v.concat([s,w]).join('\t'))}
for(let a=13;a<=24;a++)for(let b=a;b<=64;b++){
 const ab=a*b,L=a+b-2;
 // "ab<2r" follows from area1118 under the literal rank window.
 for(let r=1+Math.floor(ab/2);r<=Math.min(931,ab-3*b-1);r++){
  const E=ab-r,c=Math.min((a-1)*(b-1)-1,Math.floor(r*L/E)),lo=Math.max(b+1,Math.floor((r-1)*L/(E+1))+1);
  // DirectFiniteRankBox0711 automatically satisfied by FA width bounds.
  if(lo>c||c<L+5)continue;
  if(Math.floor((ab*c+L+c-1)/(L+c))!==r)throw Error('rank-top contradiction');
  const v=[a,b,c,r,E,L,lo,gcd(a,r)];count('literal_envelope');
  // Exact tailBox implication, not unconditional b≥44.
  if(b>=44&&(a>=16||4*(E+1)<=ab)&&E<=3*L){row(v,'literal_tail_fails');continue}
  // Exact beyond/range implication on a≤24.
  if(E>=2*L&&ab*rateA(a,b)>=1000*E){row(v,'literal_rate_fails');continue}
  if(casesFAset.has([a,b,c].join(','))){row(v,'old_casesFA49');continue}
  if(donor108set.has([a,b,r].join(','))){row(v,'old_Donor108');continue}
  if(a===24&&b===27&&r===340){row(v,'old_Donor93');continue}
  if(known.has(key(v))){row(v,'known_source_grid',known.get(key(v)));continue}
  let hit=null;
  // paid985 first branch: literal y=E suffices for positive proof. If none, unknown.
  if(E>=2*L)search:for(let j=2;j+1<a;j++){
   for(let x=Math.max(0,E-((E+j)%b));x<=E;x++){
     if(f.bill(a,b,x,E,j)&&(f.feas(a,b,x,j)||f.fan(a,b,x,j))){hit=['paid985_bill',`j=${j},x=${x},y=${E},${f.feas(a,b,x,j)?'feas':'fan'}`];break search}
   }
  }
  if(hit){row(v,...hit);continue}
  search:for(let j=2;j+1<a;j++){
   if(f.by89(a,b,c,r,E,j)){hit=['paid985_by89',String(j)];break search}
  }
  if(hit){row(v,...hit);continue}
  for(let j=2;j+1<a;j++)if(f.test1142(a,b,c,r,E,j)){hit=['paid1127_at1126',String(j)];break}
  if(hit){row(v,...hit);continue}
  search:for(let j=2;j+1<a;j++){
    if(!(f.check101(a,b,E,j)||f.check103(a,b,E,j)))continue;
    for(let t=0;t<=j;t++)if(f.acceptsV(a,b,c,r,E,j,t)){hit=['done1161_acceptsV',`j=${j},t=${t}`];break search}
  }
  if(hit){row(v,...hit);continue}
  candidates.push(v);
 }
}
// Freeze the arithmetic pass before any expensive AST evaluation.
const header='a\tb\tcHigh\tr\tE\tL\tcLow\tgcd(a,r)\tstatus\twitness_or_tri\n';
fs.writeFileSync(folder+'/FA-census-portable.tsv',header+stages.join('\n')+'\n');
fs.writeFileSync(folder+'/FA-survivors-portable.json',JSON.stringify(candidates));
console.log(JSON.stringify({r5N,knownGridN:known.size,literalGridMentions:mention.size,casesFA:casesFA.length,donor108:donor108.length,cnt,candidatesBeforeAST:candidates.length},null,2));
