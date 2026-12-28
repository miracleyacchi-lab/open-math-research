from pathlib import Path as P
import json,hashlib
D=P(__file__).resolve().parent;W=D.parents[1];q=P('/tmp/h3-1228-shared-selected');j=json.loads(P('/tmp/h3-u5-1228/pool-index.json').read_bytes());src=W/'finite-high-1227/dec28-fa143-external-physical-intake/exact-284e7c5b-fa212-fa143/cold/physical.path';ls=[P(k)for k in src.read_text().strip().split(':')]; unseen=set();names={};seen=set();todo=['JDirect','FAFixed49'];bad={};H=lambda b:hashlib.sha256(b).hexdigest()
while todo:
 n=todo.pop();
 if n in seen:continue
 seen.add(n)
 if n not in j:
  # Even if the out-of-pool basename exists, its intended raw is not inferred here.
  if n not in ['Init']and not n.startswith(('Mathlib.','Lean.','Std.','Batteries.','Aesop.','Qq.','ProofWidgets.','Plausible.','ImportGraph.')):unseen.add(n)
  continue
 v=j[n];hit=next((d/(n+'.olean')for d in ls if(d/(n+'.olean')).is_file()),None);loc='present-pinned' if hit and hit.stat().st_size==v['bytes'] and H(hit.read_bytes())==v['sha256'] else 'extra-pinned-compressed'if(q/(n+'.olean.zst')).is_file()else'extra-pinned-raw'if(q/(n+'.olean')).is_file()else'missing';names[n]={'mode':loc,'pinned':v['sha256'],'bytes':v['bytes'],'origin':v['archive']+':'+v['member']};
 if hit and loc!='present-pinned':bad[n]=H(hit.read_bytes())
 todo.extend(v['imports'])
a={m:sum(1 for v in names.values()if v['mode']==m)for m in sorted({v['mode']for v in names.values()})};print(a,'conflict',len(bad),list(bad)[:6], 'unindexed',len(unseen));(D/'original-union-compatible-before-any-JDirect-replay.json').write_text(json.dumps({'root':'977963ba','public-verification-only':True,'expected_raw_modules':names,'unindexed_basenames_not_raw_acceptances':sorted(unseen),'occupied_with_other_raw_do_not_shadow':bad,'summary':a},indent=2)+'\n')
