#!/usr/bin/env python3
"""Verify-only default; explicitly gated minimal archived object extraction. No original proof replay."""
from pathlib import Path
import argparse,hashlib,json,zipfile,shutil
H=lambda b:hashlib.sha256(b).hexdigest()
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--workspace',required=True,type=Path);p.add_argument('--plan-sha256',required=True)
p.add_argument('--output',type=Path);p.add_argument('--authorization',choices=['parent-approved-f154-new-archive-objects-only'])
a=p.parse_args();R=a.workspace.resolve();D=Path(__file__).resolve().parent;plan=D/'RESTORE-OBJECTS.json'
assert H(plan.read_bytes())==a.plan_sha256;J=json.loads(plan.read_text());assert len(J['objects'])==28 and len(J['archives'])==12

def pinned(rel,digest):
 f=(R/rel).resolve();assert f.is_relative_to(R) and f.is_file(),f
 assert H(f.read_bytes())==digest,(f,digest)
 return f
pinned(J['prior_r219_restore_plan'],J['prior_r219_restore_plan_sha256']);pinned(J['r219_selected_manifest'],J['r219_selected_manifest_sha256']);pinned(J['original_final_runner'],J['original_final_runner_sha256'])
pinned(J['previous_f963_plan'],J['previous_f963_plan_sha256'])
pinned(J['previous_f963_base_loader'],J['previous_f963_base_loader_sha256'])
pinned(J['previous_f963_runner'],J['previous_f963_runner_sha256'])
pinned(J['row154_provider_manifest'],J['row154_provider_manifest_sha256'])
# Verify existing fixed base and previous R219 stages, never restore R219 again.
for x in J['fixed_r219_existing_stages']:
 d=Path(x['dir']);pinned(str(d/x['manifest']),x['manifest_sha256']);pinned(str(d/(x['module']+'.olean')),x['object_sha256'])
 assert set((R/d/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
for x in J['fixed_base_imports']:
 d=Path(x['dir']);pinned(str(d/x['manifest']),x['manifest_sha256'])
 if x['kind']=='row154_fixed':pinned(str(d/(x['module']+'.olean')),x['object_sha256'])
objects={};archive_members=0
for x in J['archives']:
 ar=pinned(x['archive'],x['archive_sha256']);assert ar.stat().st_size==x['archive_bytes']
 with zipfile.ZipFile(ar) as z:
  assert len(z.namelist())==len(set(z.namelist())) and z.testzip() is None
  for m,sha in (x['members']|x['proof_seals']|x['accepted_status']).items():assert H(z.read(m))==sha,(ar,m)
  for m in x['accepted_status']:
   if m.endswith('.exit'):assert z.read(m)==b'exit=0\n'
   if x['kind'] in ('row154_conditional','final_F154'):assert set(z.read(m).decode().splitlines())=={'strict_exit=0','K_exit=0','import_audit_exit=0','import_audit_K_exit=0'}
  for name,y in J['objects'].items():
   if y['archive']!=x['archive']:continue
   assert Path(name).name==name and name.endswith('.olean') and name not in objects
   b=z.read(y['member']);assert len(b)==y['bytes'] and H(b)==y['sha256'];objects[name]=b
  archive_members+=len(x['members'])+len(x['proof_seals'])+len(x['accepted_status'])
assert len(objects)==len(J['objects']) and sum(map(len,objects.values()))==J['object_total_bytes']
print('VERIFY ONLY EXACT ARCHIVES',len(J['archives']),'pinned member checks',archive_members,'objects',len(objects),'bytes',J['object_total_bytes'])
if a.authorization is None:
 assert a.output is None;print('No extraction, no Lean, no original proof replay');raise SystemExit(0)
assert a.output is not None;W=a.output.resolve();assert W.is_relative_to(R) and W!=R and not W.exists()
assert shutil.disk_usage(R).free>=J['hard_disk_floor_bytes']+J['restore_reserve_bytes']+J['object_total_bytes']+1024*1024
W.mkdir();O=W/'objects';O.mkdir()
for n,b in objects.items():
 f=O/n
 with f.open('xb') as out:out.write(b)
 assert H(f.read_bytes())==J['objects'][n]['sha256']
assert shutil.disk_usage(R).free>=J['hard_disk_floor_bytes']+J['restore_reserve_bytes']
(W/'RESTORED-OBJECTS.sha256').write_text(''.join(f"{x['sha256']}  objects/{n}\n" for n,x in sorted(J['objects'].items())))
(W/'RESTORE-PLAN.sha256').write_text(a.plan_sha256+'\n')
print('EXACT PARTIAL RESTORE',W,'no Lean; smoke separately authorized')
