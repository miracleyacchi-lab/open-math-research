#!/usr/bin/env python3
"""Trace original A16 ancestors through both olean headers and canonical sources."""
import argparse, csv, sys, hashlib, json
from collections import defaultdict
from pathlib import Path
a=argparse.ArgumentParser()
a.add_argument('selected')
a.add_argument('sources',nargs='+')
a.add_argument('--headers',action='append',default=[])
a.add_argument('--pins')
args=a.parse_args()
S={r['module']:r for r in csv.DictReader(open(args.selected),delimiter='\t')}
pins=json.loads(Path(args.pins).read_text()) if args.pins else {}
H=defaultdict(dict)
for f in args.headers:
 for line in Path(f).read_text().splitlines():
  path,kind,deps=line.split('\t',2)
  p=Path(path)
  if kind not in ('true','false') or not p.is_file() or p.stem in S: continue
  with p.open('rb') as fd: h=hashlib.file_digest(fd,'sha256').hexdigest()
  H[p.stem].setdefault(h,deps)

C=defaultdict(dict)
for f in map(Path,args.sources):
 for line in f.read_text().splitlines():
  a=line.split('\t')
  if len(a)==5 and len(a[1])==40: C[a[0]][a[1]]=(a[1],a[2],a[4])
  if len(a)==7 and len(a[3])==40: C[a[0]][a[3]]=(a[3],a[6],a[5])
seen=set(); stack=set()
W=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
W.writerow(('module','status','source_git_blob','canonical_source','immediate_imports'))
def walk(m):
 if not m or m in seen: return
 if m in stack: raise RuntimeError(f'import cycle at {m}')
 stack.add(m)
 if m in S and S[m]['kind']=='package-boundary': row=['pinned-package','','','']
 elif m.startswith(('Mathlib.','Lean.','Std.','Init.','Batteries.','Aesop.','Qq.')) or m in ('Init','Lean','Mathlib'): row=['package-path-to-check','','','']
 elif m in S: row=['selected-olean','','',S[m]['immediate_imports']]
 elif m in pins and pins[m] in H[m]: row=['pinned-available-olean','','',H[m][pins[m]]]
 elif m not in pins and len(H[m])==1: row=['available-olean-candidate','','',next(iter(H[m].values()))]
 elif len(C[m])==1: row=['canonical-source-only',*next(iter(C[m].values()))]
 else: row=[('ambiguous-source' if C[m] else 'source-unindexed'),'','','']
 for d in row[-1].split(','): walk(d)
 stack.remove(m);seen.add(m);W.writerow([m,*row])
walk('Case3aRootReduction0848')
