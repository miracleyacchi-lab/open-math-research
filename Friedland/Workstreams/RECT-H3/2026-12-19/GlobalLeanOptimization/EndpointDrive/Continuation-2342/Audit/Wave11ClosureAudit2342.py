#!/usr/bin/env python3
"""Checks archive identities and traverses source imports without running Lean."""
import hashlib
import pathlib
import re
import sys

root=pathlib.Path(sys.argv[1])
pins={
  "F42566-checked-gf5":"04aecebc51b7b9774fe123f6a670e50ae34948d65c33a6c28831bbe753458cd4",
  "F42772-checked-gf5":"68f6bd0803c89134d75a24e641f1e289bd1faf03c726b5f2b2fb41b39eb31887",
  "second-completed-checked":"5ff3c7eb0e18ccf3d392d9fcf86c5240b4f6f91cb3c3e9a3706e387c3cfe2b6f"
}
for k,h in pins.items():
  assert hashlib.sha256((root/(k+".tar.gz")).read_bytes()).hexdigest()==h
  print(k,h)
source_dirs=[
  root/"second-completed-checked",
  root/"F42566-checked-gf5/freeze42566/verified",
  root/"F42772-checked-gf5",
  root/"F42566-checked-gf5/freeze42566",
]
sources={}
for sub in source_dirs:
  for p in sub.glob("*.lean"):
    if p.stem in sources and p.read_bytes()!=sources[p.stem].read_bytes():
      print("duplicate, priority kept",p.stem)
    sources.setdefault(p.stem,p)
def closure(main):
  seen=set(); pending=[main]; ext=set()
  while pending:
    leaf=pending.pop()
    if leaf in seen: continue
    file=sources.get(leaf)
    if file is None:
      ext.add(leaf);continue
    seen.add(leaf)
    for line in file.read_text().splitlines():
      m=re.match(r"^import ([A-Za-z0-9_.]+)$",line.strip())
      if m:pending.append(m[1])
  return seen,ext
for m in ["SecondCompleted","GF5ShardF42566Grid","GF5ShardF42772Grid"]:
  found,ext=closure(m)
  print(m, "source_in_these_capsules",len(found),"external_imports",*sorted(ext))
assert not list(root.glob("**/*.olean"))
print("No olean included. A fresh historical build is not a current dual receipt.")
