"""One-shot control action, never a Lean process. Generate the next native owner
only if the preceding exact combined consumer already passed all three checks.
The original global single FIFO must itself remain active. No implicit retries."""
from pathlib import Path as P
import re,subprocess as S,json,hashlib,shutil,fcntl,sys
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';cfg=d/'original696-one-lane-heavy-queue.json';target=int(sys.argv[1]);assert 1<=target<74
if (d/'pause-future-actual-696-checks').exists()or (p/'hold-new-U2-checks-until-U5-U4').exists():sys.exit('paused; nothing issued')
if shutil.disk_usage(d).free<800*(1<<20):sys.exit('less than 800 MiB free; no source expansion')
# No admission on the basis of a source or numerical local matrix result.
previous=f'U2TheActualBeforechosen696Owner{target-1}ConsumesItsGenuineGlobalAndTwoPolarEquationsWithItsStoredOriginal02And03UntilOnlyItsSevenIdenticalOriginalCoordinatesRemainDec27'
log=p/'future-ordinary-units'/previous
assert all((log/(k+'.time')).is_file()and (log/(k+'.time')).read_text().strip().endswith('exit=0')for k in ('strict','audit','K'))and(q/(previous+'.olean')).is_file(), 'Previous exact original owner did not pass strict/type/independent kernel'
# Track only the original checked generator; if the first test requires an actual fix,
# distribute that corrected generator deliberately, rather than reissuing the stale original.
expected=json.loads((p/'git-actual696-sparse286-original-02-and-03-native-matrix'/'true-generated-source-sha256.json').read_text())
assert all(hashlib.sha256((q/n).read_bytes()).hexdigest()==v['sha256']for n,v in expected.items())
assert hashlib.sha256((d/'all-74-native-physical-phase02-to03-same-matrix-pullback-with286-entries-source-audit.json').read_bytes()).hexdigest()=='3e1e2b277307644663ae009a988fb9dd3fd1951ca29a70df3ba6f6ef6e92d9f3'
S.run([sys.executable,str(d/'produce_one_owner_only_native_286_term_marked_polars_and_its_one_67dim_original_reduction_without_duplicate_dense_phase02_or_any_change_of_coordinate.py'),str(target)],check=True)
with (d/'queue-configuration-source-additions.lock').open('a')as lock:
 fcntl.flock(lock.fileno(),fcntl.LOCK_EX);old=cfg.read_bytes();a=json.loads(old);names={t['name']for t in a}
 for pattern,priority in [(f'U2Actual696Owner{target}OnlyIts286Genuine*Dec27',35),(f'U2ActualSparse696OriginalOwner{target}Native286AndRow03Paired*Dec27',36),(f'U2TheActualBeforechosen696Owner{target}ConsumesItsGenuine*Dec27',37)]:
  for f in sorted(q.glob(pattern+'.lean')):
   if f.stem in names:continue
   req=[x for x in re.findall(r'^import (\w+)$',f.read_text(),re.M)if x.startswith('U2')]
   assert all(v in names or (q/(v+'.olean')).is_file()for v in req)
   a.append(dict(action='warm',priority=priority,name=f.stem,requires=req));names.add(f.stem)
 h=hashlib.sha256(old).hexdigest();snap=d/'immutable-queue-snapshots'/(h+'.json')
 if not snap.exists():snap.write_bytes(old)
 tmp=cfg.with_suffix('.next-owner'+str(target));tmp.write_text(json.dumps(a,indent=2)+'\n');tmp.replace(cfg)
 print('deferred to existing FIFO; no Lean process started',target,len(a),hashlib.sha256(cfg.read_bytes()).hexdigest())
