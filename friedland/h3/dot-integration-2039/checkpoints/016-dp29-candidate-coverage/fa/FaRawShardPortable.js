const fs=require('fs');
const tri=require('./TriEvalFA.js');
const all=JSON.parse(fs.readFileSync(require('path').join(__dirname,'FA-survivors-portable.json')));
const a0=+process.argv[2],limit=+(process.argv[3]||999999);
const data=all.filter(v=>v[0]===a0).sort((a,b)=>a[3]-b[3]||a[1]-b[1]).slice(0,limit);
let cnt={},out=[],left=[],st=Date.now();function count(k){cnt[k]=(cnt[k]||0)+1}
for(const v of data){
 const[a,b,c,r,E,L,lo,g]=v;
 // Evaluate the intact original predicate only; UNKNOWN is never exclusion.
 const tests={unified:tri.val('Unified109.finiteA',a,b,r), W193:tri.val('Backwards107.YearEnd.W193',a,b,c)};
 let status='unresolved';
 if(E%a===0||E%b===0)status='hard_multiple_source_witness';
 else if(tests.unified===false)status='tri_unified_false';
 else if(tests.W193===false)status='tri_W193_false';
 else {
  // Keep exact separate original clauses; the mixed implication is original gcd gate,
  // and is presently unknown unless matching actual mixed definition appears.
  for(let [n,p,args] of [
   ['checked48','Checked48.physical',[a,b,c]],
   ['checked42','Checked42.sharedPay',[a,b,c]],
   ['checked59','Checked59Root.paid',[a,b,c]],
   ['checked47','Checked47.paid',[a,b,c]],
   ['charge90','Charge90.passes',[a,b,c,r]],
   ['flow66','Flow66.passes',[a,b,c,r]],
   ['rosterOne','Backwards107.rosterOneMarkedHit0031',[a,b,c]],
   ['rosterEither','Backwards107.rosterEitherMarkedHit1007',[a,b,c]],
   ['rosterAny','Backwards107.rosterAnyMarkLongHit1019',[a,b,c]],
  ]){
   tests[n]=tri.val(p,...args);if(tests[n]===true){status='tri_'+n+'_true';break;}
  }
 }
 count(status);out.push(v.concat([status,JSON.stringify(tests)]).join('\t'));
 if(status==='unresolved')left.push(v);
 if(out.length%500===0)console.error(JSON.stringify({a:a0,processed:out.length,n:data.length,sec:(Date.now()-st)/1000,cnt}))
}
const h='a\tb\tcHigh\tr\tE\tL\tcLow\tgcd(a,r)\tstatus\ttri\n';
fs.writeFileSync(__dirname+'/FA-raw-portable-shard-'+a0+'-'+limit+'.tsv',h+out.join('\n')+'\n');
fs.writeFileSync(__dirname+'/FA-raw-portable-shard-'+a0+'-'+limit+'-left.json',JSON.stringify(left));
console.log(JSON.stringify({a:a0,n:data.length,left:left.length,cnt,seconds:(Date.now()-st)/1000},null,2));
