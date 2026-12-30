"""Fail-closed exact finite closure: compare every provider against restored pinned archive checksums.
Only creates symlinks after ALL dependencies match. Do not use for an incomplete graph."""
import csv, hashlib, json, os, re, sys, zipfile
from pathlib import Path
R=Path('/workspace/scratch/2ad3bf610b58')
B=R/'h3-dot-base-recovery/base'
P=R/'h3-dot-parent-restores'
U=R/'h3-dot-2039/friedland/h3/recovery-20261230/U2-2039/unpacked'
C=R/'h3-dot-integration-candidates'
D=R/'h3-dot-base-recovery/restore-custody'
x=json.loads((C/'finite-direct-import-closure.json').read_text())
if len(sys.argv)!=2: raise SystemExit('usage: prepare_finite_verified.py NEW_WORKDIR or --audit-only')
audit_only=sys.argv[1]=='--audit-only'
if (x['unknown_project'] or x['missing_stdlib_direct']) and not audit_only:
 raise SystemExit(f"Incomplete import closure: {x['unknown_project']} / {x['missing_stdlib_direct']}")
out=Path(sys.argv[1]);
if not audit_only and out.exists(): raise SystemExit(f'workdir already exists {out}')

def sh(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for v in iter(lambda:f.read(1<<20),b''): h.update(v)
 return h.hexdigest()

def checks(f):
 ans={}
 for s in f.read_text().splitlines():
  a=re.match(r'^([0-9a-f]{64})\s+\*?(.*)$',s)
  if a: ans[a.group(2).removeprefix('./')]=a.group(1)
 return ans

def basemap(f):
 out={}
 for k,v in checks(f).items():
  if k.endswith('.olean'):
   n=Path(k).name
   if n in out and out[n]!=v: raise ValueError(f'conflicting manifest basename {n}, {f}')
   out[n]=v
 return out

cache={}
def mapf(f):
 if f not in cache: cache[f]=basemap(f)
 return cache[f]
route={}
for f in [D/'routes65.tsv',D/'registry.tsv']:
 with f.open() as stream:
  for row in csv.DictReader(stream,delimiter='\t'):
   m=row.get('name') or row.get('module'); route.setdefault(m,[]).append((row['sha256'],int(row['bytes']),f))

def expect(name,p):
 # Exact direct package provider: verify against its own pinned SHA manifest.
 if p.is_relative_to(U/'objects'):
  f=U/'SHA256SUMS';return [(checks(f).get(p.relative_to(U).as_posix()),None,f)]
 if p.is_relative_to(P/'1114-flat-objects'):
  f=P/'H3_U2_Main1114/objects.sha256';return [(mapf(f).get(p.name),None,f)]
 if p.is_relative_to(P):
  pack=P/p.relative_to(P).parts[0];f=pack/'SHA256SUMS';return [(checks(f).get(p.relative_to(pack).as_posix()),None,f)]
 maps=[(B/'scope/bin',B/'scope/SHA256SUMS'),(B/'fc/selected-objects',B/'fc/objects979.sha256'),
       (B/'now/selected-objects',B/'now/objects.sha256'),(B/'cache/objects',B/'prev/objects.sha256'),
       (B/'prev/oldlink',B/'prev/oldlink/verified.sha256'),(B/'arch',B/'arch/SHA256SUMS')]
 for path,f in maps:
  if p.is_relative_to(path):
   manifest=checks(f)
   expected=(p.relative_to(f.parent).as_posix() if p.is_relative_to(f.parent) else p.name)
   v=manifest.get(expected) or manifest.get(p.name) or manifest.get('objects/'+p.name)
   if v: return [(v,None,f)]
 if p==B/'old/Joined992.olean':
  f=B/'arch/Joined992.sha256';return [(mapf(f).get(p.name),None,f)]
 # Older route/registry provider, already verified exact archive extraction. Both pinned
 # sources are admitted only if module, byte count AND content SHA agree.
 if p.is_relative_to(B/'old/parent') or p.is_relative_to(B/'v') or p.is_relative_to(B/'old'):
  return route.get(name,[])
 return []

rows=[]; failed=[]
for name,v in sorted(x['project'].items()):
 p=Path(v['path']);
 if not p.is_file() or p.stat().st_size!=v['bytes']:
  failed.append((name,p,'size/missing'));continue
 hv=sh(p); ex=expect(name,p)
 hit=next((item for item in ex if item[0]==hv and item[1] in (None,v['bytes'])),None)
 if not hit:
  failed.append((name,str(p),hv,[(str(a),b,str(c)) for a,b,c in ex]));continue
 rows.append((name,v['bytes'],hv,str(p),str(hit[2])))
# The archived modular helper is the sole project sidecar-bearing module in
# the pinned inside65 manifest. If actually reachable, preserve its exact
# loader sidecars next to the selected .olean rather than silently omitting them.
sidecars=[]
helper='H3ConjHelperSlim2135'
if helper in x['project']:
 archive=R/'h3-dot-base-recovery/library-inputs/H3_Proofs65.zip'
 with zipfile.ZipFile(archive) as z:
  data=z.read('inside65.sha256').decode().splitlines()
  manifest={n.removeprefix('./'):h for h,n in (l.split('  ',1) for l in data if l.strip())}
 for suffix in ['.olean.server','.olean.private','.ir','.ir.sig']:
  rel='check65/'+helper+suffix
  file=B/'v'/rel; expected=manifest.get(rel)
  if expected is None or not file.is_file() or sh(file)!=expected:
   failed.append((helper+suffix,str(file),'mandatory exact sidecar absent/mismatch'));continue
  sidecars.append((helper+suffix,file.stat().st_size,expected,str(file),str(archive)+':inside65.sha256'))
if failed:
 for e in failed: print('FAIL',e)
 raise SystemExit(f'{len(failed)} files lack exact pinned checksum match; no symlinks created')
if audit_only:
 print(f'KNOWN ONLY: {len(rows)} exact pinned object checksum matches, {sum(r[1] for r in rows)} bytes plus {len(sidecars)} exact sidecars; unresolved {len(x["unknown_project"])}; no symlinks created')
 raise SystemExit(0)
out.mkdir(parents=True); obj=out/'objects';obj.mkdir()
for name,n,hv,p,origin in rows:
 target=obj.joinpath(*name.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);target.symlink_to(p)
for name,n,hv,p,origin in sidecars:
 (obj/name).symlink_to(p)
with (out/'dependencies.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','bytes','sha256','provider','pinned_manifest']);w.writerows(rows+sidecars)
(out/'dependencies.sha256').write_text(''.join(f"{hv}  {p}\n" for name,n,hv,p,origin in rows+sidecars))
(out/'finite-direct-import-closure.json').write_text(json.dumps(x,indent=2)+'\n')
print(f'ALL {len(rows)} exact pinned object checksum matches, {sum(r[1] for r in rows)} bytes plus {len(sidecars)} exact loader sidecars; flat symlink LEAN_PATH {obj}')
