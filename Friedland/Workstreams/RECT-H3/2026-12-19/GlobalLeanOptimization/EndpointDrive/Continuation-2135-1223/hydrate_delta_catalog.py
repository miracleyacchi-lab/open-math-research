#!/usr/bin/env python3
"""Hydrate the exact flat H3 delta list from the pinned single root manifest.
Usage: python hydrate_delta_catalog.py root.json flat.json shard1.json [shard2.json ...]
No network or credentials; verify each downloaded immutable shard first.
Older flat manifests are accepted unchanged. Output is a separate file.
Historical annotation hydration remains a separate optional next step.
"""
from pathlib import Path
import hashlib, json, sys

def main():
    assert len(sys.argv)>=3, "root, output, optional catalog shards"
    root,out=map(Path,sys.argv[1:3])
    assert root.resolve()!=out.resolve(), "do not overwrite authoritative root"
    m=json.loads(root.read_bytes())
    specs=m.get("delta_catalog_shards",[])
    actual={}
    for arg in sys.argv[3:]:
        p=Path(arg)
        b=p.read_bytes()
        hs=hashlib.sha256(b).hexdigest()
        if hs in actual: raise ValueError("duplicate input shard")
        actual[hs]=json.loads(b)
    expected={x["sha256"] for x in specs}
    assert len(expected)==len(specs) and set(actual)==expected,"missing, duplicate or unexpected shard"
    rows=[]
    for rec in sorted(specs,key=lambda x:x["first_record"]):
        shard=actual[rec["sha256"]]
        first,last=rec["first_record"],rec["last_record"]
        assert shard["format"]=="H3-delta-catalog-shard-v1"
        assert shard["first_record"]==first and shard["last_record"]==last
        assert shard["source_manifest_sha256"]==rec["source_manifest_sha256"]
        assert first==len(rows)+1 and last-first+1==len(shard["records"])
        rows.extend(shard["records"])
    tail=m["delta_archives"]
    if specs:
        assert len(rows)+1==m["delta_tail_first_record"]
        assert len(rows)+len(tail)==m["delta_catalog_total_count"]
    rows.extend(tail)
    m["delta_archives"]=rows
    # Strip interpretation metadata from flat output; the authoritative root
    # retains all shard locations and hashes.
    for key in ("delta_catalog_shards","delta_tail_first_record","delta_catalog_total_count","delta_catalog_reader"):
        m.pop(key,None)
    out.write_text(json.dumps(m,ensure_ascii=False,separators=(',',':'))+"\n",encoding="utf-8")
    print(f"Verified {len(specs)} immutable shards; recovered {len(rows)} exact ordered delta records.")
if __name__=="__main__": main()
