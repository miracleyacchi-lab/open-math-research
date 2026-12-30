#!/usr/bin/env python3
"""Restore exact immutable transcript ZIP from all wrappers, no overwrite."""
import hashlib,json,sys,zipfile
from pathlib import Path
H=lambda x:hashlib.sha256(x).hexdigest()
assert len(sys.argv)>=3,"usage: python restore.py FRESH_OUT.zip wrapper01.zip wrapper02.zip"
out=Path(sys.argv[1]);assert not out.exists()
pieces={};manifest=None
for name in sys.argv[2:]:
 with zipfile.ZipFile(name) as z:
  m=json.loads(z.read("slice-manifest.json"))
  assert manifest is None or m==manifest
  manifest=m
  members=[x for x in z.namelist() if x.startswith("slice") and x.endswith(".bin")]
  assert len(members)==1
  k=next(x for x in m["parts"] if x["member"]==members[0])
  b=z.read(k["member"])
  assert len(b)==k["bytes"] and H(b)==k["sha256"] and k["order"] not in pieces
  pieces[k["order"]]=b
assert manifest is not None and len(pieces)==len(manifest["parts"])
r=b""
for k in sorted(manifest["parts"],key=lambda x:x["order"]):
 assert len(r)==k["offset"]
 r+=pieces[k["order"]]
assert len(r)==manifest["bytes"] and H(r)==manifest["sha256"]
with out.open("xb") as f:f.write(r)
print("RESTORED EXACT",out,len(r),H(r))
