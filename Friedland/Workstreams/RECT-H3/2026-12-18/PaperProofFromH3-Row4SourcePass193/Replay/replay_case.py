#!/usr/bin/env python3
"""Strict Lean + fresh kernel for one generated case, no scheduling.
Large or memory-failing receivers take six independent source modules.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('src',type=Path)
p.add_argument('work',type=Path)
p.add_argument('guard',type=Path,help='A shell runner honoring CHECK_DIR and MODULE')
p.add_argument('--large-columns',type=int,default=2000)
p.add_argument('--only-receiver',type=int)
q=p.parse_args()
s=q.src.resolve()
w=q.work.resolve()
guard=q.guard.resolve()
assert s!=w
w.mkdir(parents=True,exist_ok=True)
r=json.loads((s/'selection.json').read_text())
a,b,c,rank=r['format']; fmt=f'A{a}B{b}C{c}'
metrics={v['receiver']:v for v in r['selected']}
assert set(metrics)==set(range(a))
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def cp(n):
 a=s/n; b=w/n
 if not b.exists() or a.read_bytes()!=b.read_bytes(): shutil.copyfile(a,b)
def check(m,cache=True):
 src=w/(m+'.lean'); log=w/(m+'.log'); obj=w/(m+'.olean')
 # Refuse any cached result from a different path, source or imported object.
 # Fingerprint every locally available direct import; the closed external
 # dependency paths/toolchain are fixed by the guard script.
 imports=re.findall(r'^import (\S+)$',src.read_text(),re.M)
 external=os.environ.get('H3_FROZEN_DEPENDENCY_ID')
 s=[digest(src),digest(guard),external]
 s.extend(digest(w/(i+'.olean')) for i in imports if (w/(i+'.olean')).is_file())
 marker=w/(m+'.verified.json')
 if cache and external and marker.is_file() and log.is_file() and obj.is_file() and json.loads(marker.read_text())==s and re.search(r'^kernel exit 0 ',log.read_text(),re.M):
  return True,''
 with log.open('w') as out:
  x=subprocess.run(['bash',str(guard)],env={**os.environ,'CHECK_DIR':str(w),'MODULE':m},stdout=out,stderr=subprocess.STDOUT)
 t=log.read_text()
 passed=x.returncode==0 and 'error:' not in t and 'sorryAx' not in t and re.search(r'^strict exit 0 ',t,re.M) and re.search(r'^kernel exit 0 ',t,re.M) and f'replaying {m}\n' in t
 if passed: marker.write_text(json.dumps(s)+'\n')
 else: marker.unlink(missing_ok=True)
 print(m, 'PASS' if passed else 'FAIL',flush=True)
 return bool(passed),t
for m in (f'PairedInput{fmt}',f'PairedInput{fmt}Bands'):
 cp(m+'.lean');ok,t=check(m)
 if not ok:sys.exit(t)
receivers=[q.only_receiver] if q.only_receiver is not None else list(range(a))
chosen={}
for g in receivers:
 fn=f'PairedCatalogBundle{fmt}R{g}'
 cp(fn+'.lean')
 if metrics[g]['columns']<q.large_columns:
  ok,t=check(fn)
  if ok: chosen[fn]=fn; continue
  if not re.search(r'memory|strict exit 124',t,re.I):sys.exit(t)
 subprocess.run([sys.executable,str(Path(__file__).with_name('split_bundle.py')),str(w/(fn+'.lean')),str(w)],check=True)
 stem=f'PairedCatalogSplit{fmt}R{g}'
 for stage in ('Rows','Raw','Bank','Middle','Tags','Receiver'):
  ok,t=check(stem+stage)
  if not ok:sys.exit(t)
 chosen[fn]=stem+'Receiver'
if q.only_receiver is not None: sys.exit(0)
m=f'PairedCatalogGrid{fmt}'
target=w/(m+'.lean')
expected=(s/(m+'.lean')).read_text()
for base,new in chosen.items():
 expected=expected.replace(f'import {base}\n',f'import {new}\n')
if not target.exists() or target.read_text()!=expected:target.write_text(expected)
ok,t=check(m)
if not ok:sys.exit(t)
