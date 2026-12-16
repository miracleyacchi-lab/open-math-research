"""Resolve the minimal source set. No network activity and no Lean invocation.
Usage: python3 restore.py PINNED_TREE COMPILED_FLEET [NEW_DIRECTORY]
The last argument is optional; omission means verify only.
"""
import csv
import hashlib
from pathlib import Path
import re
import sys
import zipfile

BASE=Path(__file__).resolve().parent
def need(ok, detail):
    if not ok: raise ValueError(detail)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def rows(path):
    return list(csv.DictReader(path.read_text(encoding="utf-8").splitlines(),delimiter="\t"))

def restore(tree,terminal,out=None):
    for line in (BASE/"TERMINAL.sha256").read_text().splitlines():
        value, name=line.split()
        need(name in {"PROJECT_CLOSURE.tsv","WideFleet40.lean"},"invalid terminal")
        need(digest((terminal/name).read_bytes())==value,name)
    closure=rows(terminal/"PROJECT_CLOSURE.tsv")
    paths=rows(BASE/"PATHS.tsv")
    order=(BASE/"ORDER").read_text().splitlines()
    need([r["module"] for r in closure]==[r["module"] for r in paths]==order,"order")
    need(len(set(order))==len(order)==280 and order[-1]=="WideFleet40","roster")
    checked=set()
    counts={"repository":0,"supplement":0,"terminal":0}
    with zipfile.ZipFile(BASE/"supplement.zip") as z:
        wanted=sorted(entry["path"] for entry in paths if entry["where"]=="supplement")
        need(sorted(z.namelist())==wanted,"archive members")
        def data(entry):
            m=entry["module"]
            path=Path(entry["path"])
            need(bool(re.fullmatch(r"[A-Za-z0-9_]+",m)),m)
            need(not path.is_absolute() and ".." not in path.parts and path.name==m+".lean",m)
            if entry["where"]=="repository":
                need(path.parts[0]=="Friedland",m)
                return (tree/path).read_bytes()
            if entry["where"]=="terminal":
                need(m=="WideFleet40",m)
                return (terminal/path).read_bytes()
            need(entry["where"]=="supplement" and len(path.parts)==1,m)
            return z.read(str(path))
        for entry,record in zip(paths,closure):
            m=entry["module"]
            raw=data(entry)
            need(digest(raw)==record["source_sha256"],m+": sha256")
            oid=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
            need(oid==entry["git_blob"],m+": git id")
            deps=re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)',raw.decode())
            need(",".join(deps)==record["direct_imports"],m+": import list")
            for d in deps:
                need(d in checked or d.split('.')[0] in {'Mathlib','Lean','Init','Batteries','Std','Aesop'},m+" unsatisfied: "+d)
            checked.add(m)
            counts[entry["where"]]+=1
        need(counts=={"repository":213,"supplement":66,"terminal":1},"source counts")
        if out is not None:
            out.mkdir(exist_ok=False)
            for entry,record in zip(paths,closure):
                raw=data(entry)
                need(digest(raw)==record["source_sha256"],entry["module"]+": changed")
                with (out/(entry["module"]+".lean")).open("xb") as f:f.write(raw)
    print("Sources and import order verified:",counts)
    print("No compilation or kernel replay performed.")
if __name__=="__main__":
    if len(sys.argv) not in (3,4):raise SystemExit(__doc__)
    restore(*map(Path,sys.argv[1:]))
