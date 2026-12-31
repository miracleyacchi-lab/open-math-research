#!/usr/bin/env python3
"""Source only. Verify exact ZIP sources, then optionally restore only 12 olean objects into a new directory. No Lean, no proof replay, no original writes."""
from pathlib import Path
import argparse,hashlib,json,zipfile,shutil
H=lambda b:hashlib.sha256(b).hexdigest()
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',required=True,type=Path);p.add_argument('--plan-sha256',required=True);p.add_argument('--output',type=Path);p.add_argument('--authorization',choices=['parent-approved-r219-fresh-object-restore-only']);a=p.parse_args()
R=a.workspace.resolve();D=Path(__file__).resolve().parent;plan=D/'RESTORE-OBJECTS.json';assert H(plan.read_bytes())==a.plan_sha256;J=json.loads(plan.read_text());assert len(J['objects'])==12
# Verify exact prior selected and conditional restore records. Read-only, no extraction.
S=R/J['selected_manifest'];assert H(S.read_bytes())==J['selected_manifest_sha256'];Q=json.loads(S.read_text())
for x in Q['exact_base_imports']:
 m=R/x['dir']/x['manifest'];assert H(m.read_bytes())==x['manifest_sha256']
for x in J['fixed_FB_conditional_prior'].values():
 m=R/x['fixed_prior_manifest'];assert H(m.read_bytes())==x['manifest_sha256']
groups={}
for name,x in J['objects'].items():
 assert Path(name).name==name and name.endswith('.olean')
 archive=(R/x['archive']).resolve();assert archive.is_relative_to(R);groups.setdefault(archive,[]).append((name,x))
assert len(groups)==5
total=0
for archive,rows in groups.items():
 assert all(H(archive.read_bytes())==x['archive_sha256'] for _,x in rows)
 with zipfile.ZipFile(archive) as z:
  assert z.testzip() is None
  for name,x in rows:
   b=z.read(x['member']);assert len(b)==x['bytes'] and H(b)==x['sha256'];total+=len(b)
assert total==J['object_total_bytes']
print('VERIFY-ONLY ALL EXACT',len(J['objects']),total,'bytes')
if a.authorization is None:
 assert a.output is None
 print('No extraction, Lean or proof replay');raise SystemExit(0)
assert a.output is not None
W=a.output.resolve();assert W.is_relative_to(R) and not W.exists()
# Reserve enough to keep original safety floor plus additional16MiB throughout. No cleanup/deletion.
assert shutil.disk_usage(R).free>=J['hard_disk_floor_bytes']+J['restore_reserve_bytes']+total+1024*1024
W.mkdir()
for archive,rows in groups.items():
 with zipfile.ZipFile(archive) as z:
  for name,x in rows:
   b=z.read(x['member']);assert len(b)==x['bytes'] and H(b)==x['sha256'];f=W/name
   with f.open('xb') as out:out.write(b)
   assert H(f.read_bytes())==x['sha256']
assert shutil.disk_usage(R).free>=J['hard_disk_floor_bytes']+J['restore_reserve_bytes']
(W/'RESTORED-OBJECTS.sha256').write_text(''.join(f"{x['sha256']}  {n}\n" for n,x in sorted(J['objects'].items())))
print('EXTRACTED EXACT OBJECTS ONLY',W,'No Lean; further smoke requires separate authorization')
