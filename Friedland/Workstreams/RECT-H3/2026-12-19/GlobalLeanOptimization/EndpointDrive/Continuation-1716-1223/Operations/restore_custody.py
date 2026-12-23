#!/usr/bin/env python3
"""Restore content-addressed local-only research delta after fetching immutable
CUSTODY-DIFF parts and LOCAL-CUSTODY-LEDGER. Never overwrite differing bytes.
Uses ORIGINAL workspace-relative paths, not the old absolute machine path.
Other rows are references to old/new immutable Git archives, not in this delta.
"""
from pathlib import Path,PurePosixPath
import argparse,csv,gzip,tarfile,hashlib,io
p=argparse.ArgumentParser();p.add_argument('--parts',required=True);p.add_argument('--ledger',required=True);p.add_argument('--out',required=True);o=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
mf=Path(o.parts);root=Path(o.out).resolve();root.mkdir(exist_ok=True,parents=True)
chunks=[]
for l in mf.read_text().splitlines():
 h,n=l.split(maxsplit=1);part=mf.parent/Path(n).name
 b=part.read_bytes()
 if sha(b)!=h:raise ValueError('part SHA mismatch '+str(part))
 chunks.append(b)
rows=list(csv.DictReader(gzip.open(o.ledger,'rt',encoding='utf8'),delimiter='\t'));count=0
with tarfile.open(fileobj=io.BytesIO(b''.join(chunks))) as t:
 members={m.name:m for m in t if m.isfile()}
 for x in rows:
  if x['custody']!='LOCAL_UNINDEXED_DIFFERENTIAL':continue
  h=x['sha256']; rel=PurePosixPath(x['original_workspace_path'])
  if rel.is_absolute() or '..' in rel.parts:raise ValueError('unsafe path '+str(rel))
  out=root/rel
  if out.exists():
   if sha(out.read_bytes())!=h:raise ValueError('refusing overwrite '+str(out))
   continue
  b=t.extractfile(members[h]).read()
  if sha(b)!=h or len(b)!=int(x['bytes']):raise ValueError('member mismatch '+h)
  out.parent.mkdir(exist_ok=True,parents=True);out.write_bytes(b);count+=1
print('restored exact local differential paths',count)
