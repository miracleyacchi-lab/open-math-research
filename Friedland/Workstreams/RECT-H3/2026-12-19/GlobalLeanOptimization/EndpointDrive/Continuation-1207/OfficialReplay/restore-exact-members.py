#!/usr/bin/env python3
"""Restore selected original OLeans from one checksum-pinned archive.
No Lean recompilation. For a receipt-bearing BATCH, restore verified original
sources, logs and audit lists too. No ambient import search.
"""
from argparse import ArgumentParser
from pathlib import Path
import csv,hashlib,io,json,os,re,shutil,tarfile,tempfile,time
p=ArgumentParser(description=__doc__)
p.add_argument("members",type=Path)
p.add_argument("archive",type=Path)
p.add_argument("dest",type=Path)
p.add_argument("module",nargs="+")
a=p.parse_args()
start=time.monotonic()
def digest(b):return hashlib.sha256(b).hexdigest()
assert not a.dest.exists(),"restore destination must not already exist"
want=set(a.module)
assert all(re.fullmatch(r'[A-Za-z0-9_]+',m) for m in want)
raw=a.archive.read_bytes(); ash=digest(raw)
c={}
with a.members.open() as f:
    for r in csv.DictReader(f,delimiter="\t"):
        if r["module"] in want and ash==r["archive_sha256"]:
            m=r["module"]
            if m in c:
                assert (c[m]["archive_member"],c[m]["olean_sha256"])==(r["archive_member"],r["olean_sha256"])
            c[m]=r
assert set(c)==want,("archive lacks exact pins for",sorted(want-c.keys()))
d=Path(tempfile.mkdtemp(prefix="recover-p38-",dir=a.dest.parent))
try:
    keys=sorted(want);total=0
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:*") as tf:
        def read(path):
            m=tf.getmember(path)
            assert m.isfile(),path
            return tf.extractfile(m).read()
        try: manifest=json.loads(read("BATCH.json"))
        except KeyError: manifest=None
        mrows={Path(x["object"]).stem:x for x in manifest["modules"]} if manifest else {}
        for n in keys:
            r=c[n]; b=read(r["archive_member"]); assert digest(b)==r["olean_sha256"],n
            (d/(n+".olean")).write_bytes(b);total+=len(b)
            if n not in mrows: continue
            x=mrows[n]
            for y,member in sorted(x.items()):
                if y=="object":continue
                assert Path(member).name==member,member
                b=read(member);assert digest(b)==manifest["sha256"][member],member
                (d/member).write_bytes(b);total+=len(b)
    meta=dict(archive_sha256=ash,installed=keys,installed_bytes=total,paired_batch=bool(manifest),
              elapsed_s=round(time.monotonic()-start,3),classification="exact-byte-recovery-no-Lean-run")
    (d/"CUSTODY.json").write_text(json.dumps(meta,indent=2)+"\n")
    os.rename(d,a.dest)
    print(json.dumps(meta,sort_keys=True))
except BaseException:
    shutil.rmtree(d)
    raise
