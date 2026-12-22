#!/usr/bin/env python3
"""Link selected OLean hashes to pinned, locally available historical archives.
Hash each archive once; never extract pathnames from the archive to disk.
The result is custody evidence, not proof verification.
"""
import csv, hashlib, io, json, tarfile, time
from collections import defaultdict, Counter
from pathlib import Path
from argparse import ArgumentParser
p=ArgumentParser(description=__doc__)
p.add_argument("workspace",type=Path)
p.add_argument("output",type=Path)
p.add_argument("--selected",type=Path,required=True)
p.add_argument("--parts",type=Path,required=True)
p.add_argument("--extra-pins",type=Path)
p.add_argument("--legacy-root",type=Path,action="append",default=[])
p.add_argument("--seal",nargs=3,action="append",metavar=("DIR","COMMIT","REPO_PREFIX"),default=[])
a=p.parse_args()
t=time.monotonic()
def rows(f):
    with f.open() as h:return list(csv.DictReader(h,delimiter="\t"))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
want={x["module"]:x["olean_sha256"] for x in rows(a.selected) if x["kind"]=="research"}
old=set(want)
if a.extra_pins:
    for r in rows(a.extra_pins):
        if r["module"] not in want:want[r["module"]]=r["original_olean_sha256"]
members=defaultdict(list)
availability=[]
groups=defaultdict(list)
index=defaultdict(list)
for r in rows(a.parts):groups[(r["archive_sha256"],r["commit"],r["archive"])].append(r)
for rel in a.legacy_root:
    d=a.workspace/rel
    for f in d.rglob("*"):
        if f.is_file() and (".tar" in f.name or f.suffix==".zip"):index[f.name].append(f)
part_cache={}
archive_cache={}
stats=Counter()
def scan(raw,dig):
    if dig in archive_cache:return archive_cache[dig]
    accepted=[]
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:*") as tf:
        for m in tf:
            if not m.isfile():continue
            n=Path(m.name).stem
            if not m.name.endswith(".olean") or n not in want:continue
            h=sha(tf.extractfile(m).read())
            if h==want[n]: accepted.append((n,h,m.name))
            else: stats["foreign_hash_members"]+=1
    archive_cache[dig]=accepted
    return accepted
def record(raw, dig, rev, key, count):
    for n,h,member in scan(raw,dig):
        members[n].append([n,h,rev,key,dig,str(count),member])
    availability.append([key,rev,dig,str(count),str(len(raw)),str(len(scan(raw,dig))),"read-matched-archive"])
for (dig,rev,ar),entries in sorted(groups.items()):
    fs=sorted(entries,key=lambda r:int(r["part_index"]))
    assert [int(r["part_index"]) for r in fs]==list(range(len(fs))),ar
    base=Path(ar).name
    n=int(fs[0]["archive_bytes"])
    raw=None
    # Existing complete archive first. No network and no repeated blob reconstruction.
    for f in index[base]:
        if f.stat().st_size==n:
            b=f.read_bytes()
            if sha(b)==dig:raw=b;break
    if raw is None:
        complete=[]
        for row in fs:
            key=row["git_blob"]
            if key not in part_cache:
                for f in index[Path(row["part_path"]).name]:
                    b=f.read_bytes()
                    if blob(b)==key:part_cache[key]=b;break
                else:part_cache[key]=None
            v=part_cache[key]
            if v is None:break
            complete.append(v)
        if len(complete)==len(fs):
            b=b"".join(complete)
            if len(b)==n and sha(b)==dig:raw=b
    if raw is None:
        availability.append([ar,rev,dig,str(len(fs)),str(n),"","not-local-at-recorded-sha"]);continue
    record(raw,dig,rev,ar,len(fs))
for directory,rev,prefix in a.seal:
    d=a.workspace/directory
    for r in rows(d/"CHECKPOINTS.tsv"):
        f=d/r["archive"]; b=f.read_bytes()
        assert sha(b)==r["archive_sha256"] and len(b)==int(r["bytes"]),f
        record(b,r["archive_sha256"],rev,prefix+r["archive"],1)
a.output.mkdir(parents=True,exist_ok=True)
def write(name,fields,data):
    with (a.output/name).open("w") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n");w.writerow(fields);w.writerows(data)
write("ARCHIVES.tsv","locator commit archive_sha256 parts bytes matched_members status".split(),availability)
write("MEMBERS.tsv","module olean_sha256 commit locator archive_sha256 parts archive_member".split(),[r for k in sorted(members) for r in sorted(members[k])])
write("NOT-IN-INDEX.tsv","module pinned_sha256 category".split(),[(n,want[n],"selected" if n in old else "additional-original") for n in sorted(want.keys()-members.keys())])
print(json.dumps(dict(indexed_archive_hashes=len(archive_cache),archive_locators=len(availability),selected=len(old),
  selected_located=len(old&members.keys()),extra_located=len(members.keys()-old),matched_member_records=sum(map(len,members.values())),
  foreign_hash_members=stats["foreign_hash_members"],elapsed_s=round(time.monotonic()-t,3)),sort_keys=True))
