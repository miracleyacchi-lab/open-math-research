#!/usr/bin/env python3
"""Restore historic manifest annotations while retaining current records.
Usage: python hydrate_history_chain.py current.json output.json manifest.v222.full.json manifest.v229.full.json [...]
All input snapshots are verified against exact SHA256s in current manifest.
No network, no credentials, no overwrites of the current live manifest."""
import sys,json,hashlib
from pathlib import Path
assert len(sys.argv)>=4
cur,out=map(Path,sys.argv[1:3]);p=json.loads(cur.read_bytes())
snap={}
for s in sys.argv[3:]:
    b=Path(s).read_bytes()
    snap[hashlib.sha256(b).hexdigest()]=json.loads(b)
for name,entry in list(p.items()):
    if not name.startswith("historical_annotations_archive_v"):continue
    h=snap[entry['full_manifest_sha256']]
    ks=entry['relocated_keys']
    assert len(ks)==len(set(ks))
    assert hashlib.sha256((json.dumps({k:h[k] for k in ks},ensure_ascii=False,separators=(',',':'))+'\n').encode()).hexdigest()==entry['annotation_sha256']
    for k in ks:
        if k not in p:p[k]=h[k]
    print("Verified",name,len(ks))
out.write_text(json.dumps(p,ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8')
print("All current delta entries remain:",len(p['delta_archives']))
