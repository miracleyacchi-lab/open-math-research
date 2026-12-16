from pathlib import Path
import re, subprocess, sys, hashlib
root = Path(__file__).resolve().parent
git = ["git", "-C", sys.argv[1]]
base = "7807d0a9f30fd15738a8d265cbe78984e697b9d2"
path = "Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Target.lean"
def read(p): return subprocess.check_output([*git,"show",f"{base}:{p}"])
fields = re.search(r"structure PaperInputs : Prop where\n(.*?)\ntheorem",read(path).decode(),re.S)[1]
names = re.findall(r"^  (\w+)\s*:\s*",fields,re.M)
plan = [row.split("\t")[0] for row in (root/"fields.tsv").read_text().splitlines()]
assert names == plan and len(set(plan)) == 13
rows = (root/"CHECKED.tsv").read_text().splitlines()
for row in rows:
    name, digest, path = row.split("\t")
    source = read(path)
    assert name in names and re.search(rb"^theorem "+name.encode()+rb"\s",source,re.M)
    assert hashlib.sha256(source).hexdigest() == digest
assert len(rows) == 3
print("13 fields mapped; 3 exact-signature artifacts pinned. Not a Lean replay.")
