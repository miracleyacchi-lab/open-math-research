"""Relocate only known original receipt paths, compare all hashes, never run sources."""
from pathlib import Path
import hashlib,sys
def check(ok,label):
    if not ok:raise SystemExit("mismatch: "+label)
root=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for row in (root/'LOCAL_RECEIPTS.tsv').read_text().splitlines()[1:]:
    name,digest=row.split('\t')
    r=root/'Receipts'/name[:-5]
    check(sha(r/'SHA256SUMS')==digest,name)
    for term in (r/'SHA256SUMS').read_text().splitlines():
        val,target=term.split('  ')
        if target==name: p=root/'Sources'/target
        elif target in ['logs/'+name[:-5]+ext for ext in ['.log','.ok']]: p=root/'Logs'/Path(target).name
        elif target in ['ORDER','REPLAY.md','INPUT_SHA256']: p=r/target
        else: raise SystemExit('unexpected original path')
        check(sha(p)==val,target)
    print(name,'receipt hash OK')
