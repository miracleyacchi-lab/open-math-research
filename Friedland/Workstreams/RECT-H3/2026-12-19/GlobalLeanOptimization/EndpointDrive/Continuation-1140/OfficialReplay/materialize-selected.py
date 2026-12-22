#!/usr/bin/env python3
"""Atomic, no-Lean reconstruction of a pinned partial or complete research closure.
Run on an empty destination with readModuleData TSVs from already accepted receipts.
The resulting directory alone is not a verifier or evidence of a complete closure.
"""
import argparse, csv, hashlib, json, os, shutil, tempfile, time
from collections import defaultdict
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('selected', type=Path); p.add_argument('frontier', type=Path)
p.add_argument('destination', type=Path); p.add_argument('headers', nargs='+', type=Path)
p.add_argument('--allow-partial', action='store_true')
a=p.parse_args(); start=time.monotonic()
def digest(x):
    with x.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def tsv(x):
    with x.open() as f: return list(csv.DictReader(f,delimiter='\t'))
pending=tsv(a.frontier)
if pending and not a.allow_partial: p.error(f'{len(pending)} unresolved imports; refusing full rehydration')
if a.destination.exists(): p.error('destination already exists')
index=defaultdict(set)
def module_path(n):
    items=n.split('.')
    if any(not s or s in ('.','..') or '/' in s or '\\' in s for s in items): raise ValueError(n)
    return Path(*items).with_suffix('.olean')
for inp in a.headers:
    for line in inp.read_text().splitlines():
        path, kind, _ = line.split('\t',2)
        if kind in ('true','false') and (q:=Path(path)).is_file(): index[q.name].add(q)
sel=tsv(a.selected); research=[r for r in sel if r['kind']=='research']
assert len({r['module'] for r in sel})==len(sel)
stage=Path(tempfile.mkdtemp(prefix='rehydrate-',dir=a.destination.parent))
size=0
try:
    for row in research:
        rel=module_path(row['module']); h=row['olean_sha256']
        src=next((x for x in sorted(index[rel.name]) if x.parts[-len(rel.parts):]==rel.parts and digest(x)==h),None)
        if src is None: raise ValueError(f'original object not found: {row["module"]} {h}')
        dst=stage/rel; dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,dst)
        if digest(dst)!=h: raise ValueError(f'copy mismatch: {rel}')
        size+=dst.stat().st_size
    meta=dict(research=len(research),standard_boundary=len(sel)-len(research),copied_bytes=size,unresolved=len(pending),
              selected_sha256=digest(a.selected),frontier_sha256=digest(a.frontier),elapsed_seconds=round(time.monotonic()-start,3))
    for f in [a.selected,a.frontier]: shutil.copyfile(f,stage/f.name)
    (stage/'rehydration.json').write_text(json.dumps(meta,indent=2)+'\n')
    os.rename(stage,a.destination)
    print(json.dumps(meta))
except BaseException:
    shutil.rmtree(stage)
    raise
