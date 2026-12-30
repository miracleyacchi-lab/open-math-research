#!/usr/bin/env python3
"""Verify persisted ZIP custody against the pinned unified index. Safe new-dir extraction is optional.
This doesn't assert proof closure or rebuild Lean; use per-checkpoint REPLAY/README for strict and K.
"""
import argparse, hashlib, json, pathlib, zipfile, sys
p=argparse.ArgumentParser()
p.add_argument('manifest', type=pathlib.Path)
p.add_argument('archives',type=pathlib.Path,help='directory with downloaded archive files')
p.add_argument('--name',action='append',help='restrict to these filenames')
p.add_argument('--extract-to',type=pathlib.Path,help='new destination; one isolated directory per ZIP')
a=p.parse_args()
m=json.loads(a.manifest.read_text('utf-8'))
if a.extract_to and a.extract_to.exists(): raise SystemExit('Refusing existing extraction destination.')
if a.extract_to: a.extract_to.mkdir(parents=True)
wanted=[x for x in m['archives'] if not a.name or x['name'] in a.name]
if a.name and set(a.name)!=set(x['name'] for x in wanted): raise SystemExit('Unknown archive name')
ok=0; bad=[]
for x in wanted:
    f=a.archives/x['name']
    try:
        with f.open('rb') as s: h=hashlib.file_digest(s,'sha256').hexdigest()
        if h!=x['sha256']: raise ValueError('SHA256 mismatch')
        with zipfile.ZipFile(f) as z:
            if z.testzip(): raise ValueError('ZIP member CRC failure')
            if a.extract_to:
                d=a.extract_to/x['name'].removesuffix('.zip')
                d.mkdir()
                for member in z.infolist():
                    path=d/member.filename
                    if not path.resolve().is_relative_to(d.resolve()) or (member.external_attr>>16)&0o170000==0o120000:
                        raise ValueError('unsafe path or symlink')
                    if member.is_dir(): path.mkdir(parents=True,exist_ok=True)
                    else:
                        path.parent.mkdir(parents=True,exist_ok=True)
                        with z.open(member) as r,path.open('xb') as w:
                            import shutil
                            shutil.copyfileobj(r,w)
        print('PASS',x['name'],h); ok+=1
    except Exception as e:
        print('FAIL',x['name'],str(e));bad.append(x['name'])
print(f'{ok}/{len(wanted)} archives verified. Full offline proof reconstruction is a separate task.')
sys.exit(bool(bad))
