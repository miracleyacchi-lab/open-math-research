#!/usr/bin/env python3
"""Exact accepted archive restore only, no Lean or original generic object read."""
from pathlib import Path
import hashlib,json,sys,zipfile
R=Path(sys.argv[1]).resolve();S=Path(sys.argv[2]).resolve();archives=Path(sys.argv[3]).resolve();W=Path(sys.argv[4]).resolve();assert not W.exists()
sha=lambda b:hashlib.sha256(b).hexdigest()
plan=json.loads((S/'RESTORE-SMOKE-PLAN.json').read_text());assert sha((S/'RestoredFA1335GenericChainSmoke2039.lean').read_bytes())==plan['alias_source_sha256']
assert sha((S/'FAV24CommonGrid2039.original.lean.txt').read_bytes())==plan['original_type_source_sha256']
base=[]
for m in plan['fixed_actual_base']:
 d=R/m['stage_dir'];p=d/m['manifest'];assert sha(p.read_bytes())==m['manifest_sha256'];rows={}
 for l in p.read_text().splitlines():
  h,n=l.split('  ',1);assert n not in rows;rows[n]=h;assert sha((d/n).read_bytes())==h
 assert rows[m['object']]==m['object_sha256']
 status=(d/('selected-core.accepted-status.txt' if m['label']=='F' else 'stage.status.txt')).read_text().splitlines();assert 'K_exit=0' in status
 if m['label'].startswith('DP-'):assert {'strict_exit=0','K_exit=0','import_audit_K_exit=0'}<=set(status)
 if m['label']=='Support':assert {'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0'}<=set(status)
 base.append({**m,'actual_dir':str(d)})
# Verify every archive and accepted-manifest entry before writing any restored objects.
ready=[]
for m in plan['archived_generic_modules']:
 p=archives/m['archive'];assert p.is_file() and p.stat().st_size==m['archive_bytes'] and sha(p.read_bytes())==m['archive_sha256']
 with zipfile.ZipFile(p) as z:
  assert z.testzip() is None;names=z.namelist();assert len(names)==len(set(names));manifest=z.read('MANIFEST.sha256').decode();rows={}
  for l in manifest.splitlines():
   h,n=l.split('  ',1);assert n not in rows and sha(z.read(n))==h;rows[n]=h
  assert set(names)==set(rows)|{'MANIFEST.sha256'}
  mp='accepted/'+m['accepted_manifest'];assert sha(z.read(mp))==m['accepted_manifest_sha256'];accepted={}
  for l in z.read(mp).decode().splitlines():
   h,n=l.split('  ',1);assert n not in accepted and Path(n).name==n;assert sha(z.read('accepted/'+n))==h;accepted[n]=h
  assert accepted[m['object']]==m['object_sha256'] and len(z.read('accepted/'+m['object']))==m['object_bytes']
  assert set(z.read('accepted/stage.status.txt').decode().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
  if m['label']=='Packet':assert m['accepted_manifest'].endswith('-v2.sha256') # historical malformed original remains bytes only
  entries={n.removeprefix('accepted/'):z.read(n) for n in names if n.startswith('accepted/')};assert all(Path(n).name==n for n in entries)
  assert set(entries)==set(accepted)|{m['accepted_manifest']}
 ready.append((m,entries))
W.mkdir();restored=W/'restored';restored.mkdir();results=[]
for m,entries in ready:
 d=restored/m['label'];d.mkdir()
 for n,b in entries.items():
  q=d/n;assert not q.exists();q.write_bytes(b);assert sha(q.read_bytes())==sha(b)
 obj=d/m['object'];assert sha(obj.read_bytes())==m['object_sha256'];results.append({**m,'archive_path':str(archives/m['archive']),'restored_object_path':str(obj),'restored_manifest_path':str(d/m['accepted_manifest']),'entries':len(entries)})
(W/'RestoredFA1335GenericChainSmoke2039.lean').write_bytes((S/'RestoredFA1335GenericChainSmoke2039.lean').read_bytes())
(W/'RESTORE-SMOKE-PLAN.json').write_bytes((S/'RESTORE-SMOKE-PLAN.json').read_bytes())
(W/'RESTORE-SMOKE-SOURCE.sha256').write_bytes((S/'RESTORE-SMOKE-SOURCE.sha256').read_bytes())
(W/'restored-paths.json').write_text(json.dumps({'status':'Exact archive restore only, no actual Lean import checked yet','restored':results,'fixed_base':base},indent=2)+'\n')
print('RESTORED 4 exact archive stages',sum(m['object_bytes'] for m in results),'main object bytes; verified every archive and accepted-manifest member. No original generic object used.')
