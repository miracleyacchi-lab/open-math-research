#!/usr/bin/env python3
"""Use exact restored objects first; remove original selected-stage provider and restored modules from FB shadow path."""
from pathlib import Path
import os,sys,json,hashlib
R,W,P=map(lambda x:Path(x).resolve(),sys.argv[1:4]);J=json.loads(P.read_text());FB=(R/'h3-dot-fb-lead').resolve();O=(W/'objects').resolve();S=W/'fb-existing-base-shadow';assert W.is_relative_to(R) and O.is_dir() and not S.exists();names=set(J['objects']);
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for n,x in J['objects'].items():assert (O/n).is_file() and H(O/n)==x['sha256']
S.mkdir();copied=0
# FB is a flat project provider; do not expose its original copies of any restored object/sidecar.
for p in FB.iterdir():
 if not p.is_file() or ('.olean' not in p.name and '.ilean' not in p.name):continue
 if any(p.name==n or p.name.startswith(n+'.') or p.name==n.removesuffix('.olean')+'.ilean' for n in names):continue
 q=S/p.name;q.symlink_to(p.resolve());copied+=1
oldjoint=(R/'h3-dot-integration-verified/fa-r192-r207-joint-selected-stage001-2039-v1').resolve()
paths=[O];seen={O};shadowed=False
for p in os.environ['F963_BASE_LEAN_PATH'].split(':'):
 if not p:continue
 pp=Path(p).resolve()
 if pp==oldjoint:continue
 if pp==FB:pp=S.resolve();shadowed=True
 if pp in seen:continue
 # Prior actual import path can include nonexistent optional package output dirs; retain them exactly.
 if pp.is_dir():
  for n in names:assert not (pp/n).exists(),('original fallback provider for restored module',str(pp),n)
 paths.append(pp);seen.add(pp)
assert shadowed and oldjoint not in paths and FB not in paths
# All exact fixed selected-base directories from archived R192/R207 and prior R219 are in the actual path.
for x in J['fixed_base_imports']:
 p=(R/x['dir']).resolve();assert p in paths or (p==FB and S.resolve() in paths),('missing expected fixed base provider',str(p))
# Verify first real lookup independently for each restored module.
first={}
for n,x in J['objects'].items():
 m=next(p/n for p in paths if (p/n).is_file());assert m==O/n and H(m)==x['sha256'];first[n]=str(m)
(W/'RESTORE-FIRST-RESOLUTION.json').write_text(json.dumps({'first':first,'shadow_links':copied,'excluded_original_joint_path':str(oldjoint),'original_FB_path_removed':str(FB),'base_paths':[str(p) for p in paths[1:]]},indent=2)+'\n')
print(':'.join(map(str,paths)))
