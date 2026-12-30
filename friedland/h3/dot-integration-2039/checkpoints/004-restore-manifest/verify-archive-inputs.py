#!/usr/bin/env python3
"""Read-only verification of the canonical input archives in one or more directories.
No archive is generated, overwritten, or accepted merely by name.
"""
import argparse, hashlib, json, pathlib, sys
p=argparse.ArgumentParser()
p.add_argument('directories',nargs='+',type=pathlib.Path)
p.add_argument('--manifest',type=pathlib.Path,default=pathlib.Path(__file__).with_name('RESTORE-MANIFEST-v1.json'))
a=p.parse_args()
m=json.loads(a.manifest.read_text())
bad=[];ok=[]
for e in m['required_inputs']:
 paths=[d/e['name'] for d in a.directories if (d/e['name']).is_file()]
 if not paths:
  bad.append((e['name'],'missing'));continue
 found=False
 for f in paths:
  if f.stat().st_size!=e['bytes']:continue
  with f.open('rb') as h:sha=hashlib.file_digest(h,'sha256').hexdigest()
  if sha==e['sha256']:
   print('OK',e['name'],e['sha256']);found=True;break
 if found:ok.append(e['name'])
 else:bad.append((e['name'],'SHA256/size mismatch'))
for name,reason in bad:print('FAIL',name,reason,file=sys.stderr)
print(f'{len(ok)}/{len(m["required_inputs"])} verified')
sys.exit(1 if bad else 0)
