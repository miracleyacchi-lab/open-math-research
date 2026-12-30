"""Python 3.9+. Run in a checkout containing the 58 parts."""
from pathlib import Path
import hashlib, zipfile, tempfile, shutil
base=Path(__file__).resolve().parent
target=base/'H3_V24_U2_2039.zip'
expected='75912f038f71aebbd99579c82974648918072bfc29194ba46355fc2b8c910213'
def check(ok,name):
    if not ok: raise SystemExit('Mismatch: '+str(name))
lines=(base/'parts.sha256').read_text().splitlines()
check(len(lines)==58,'part count')
with tempfile.TemporaryDirectory(dir=base) as tmp:
    out=Path(tmp)/target.name
    full=hashlib.sha256()
    with out.open('wb') as f:
        for i,line in enumerate(lines):
            sha,name=line.split()
            check(name==target.name+f'.part{i:03}',name)
            data=(base/name).read_bytes()
            check(hashlib.sha256(data).hexdigest()==sha,name)
            f.write(data)
            full.update(data)
    check(full.hexdigest()==expected,'zip')
    with zipfile.ZipFile(out) as z:
        manifest=z.read('SHA256SUMS').decode().splitlines()
        check(len(manifest)==1444,'manifest')
        for line in manifest:
            sha,name=line.split('  ',1)
            check(hashlib.sha256(z.read(name)).hexdigest()==sha,name)
    if target.exists():
        with target.open('rb') as f:
            h=hashlib.sha256()
            for b in iter(lambda:f.read(1048576),b''): h.update(b)
        check(h.hexdigest()==expected,target)
    else: out.rename(target)
print('Verified',target,expected)
