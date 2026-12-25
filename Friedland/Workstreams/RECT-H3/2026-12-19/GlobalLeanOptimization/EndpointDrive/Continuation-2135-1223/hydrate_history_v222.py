#!/usr/bin/env python3
"""Rehydrate full annotations from pinned historical flat manifest.
Usage: python hydrate_history.py current.json manifest.v222.full.json output.json
No network or credentials. Historical keys never shadow current fields."""
import sys,json,hashlib
from pathlib import Path
assert len(sys.argv)==4
cur,hist,out=map(Path,sys.argv[1:]);p=json.loads(cur.read_bytes());raw=hist.read_bytes()
entry=p['historical_annotations_archive_v222']
assert hashlib.sha256(raw).hexdigest()==entry['full_manifest_sha256']
h=json.loads(raw);assert h['revision']==222
keys=entry['relocated_keys'];assert len(keys)==len(set(keys))
assert all(k in h for k in keys)
assert hashlib.sha256((json.dumps({k:h[k] for k in keys},ensure_ascii=False,separators=(',',':'))+'\n').encode()).hexdigest()==entry['annotation_sha256']
for k in keys:
 if k not in p: p[k]=h[k]
p['historical_annotations_archive_v222']['hydrated']=True
out.write_text(json.dumps(p,ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8')
print('Verified historical annotations',len(keys),'current delta list',len(p['delta_archives']))
