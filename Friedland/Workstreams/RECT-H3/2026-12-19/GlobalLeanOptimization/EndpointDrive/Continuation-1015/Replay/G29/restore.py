from pathlib import Path
import hashlib, shutil, re
b=Path(__file__).resolve().parent
root=Path.cwd()
def check(manifest,base):
    for line in (b/manifest).read_text().splitlines():
        sha,f=line.split('  ',1)
        assert re.fullmatch('[0-9a-f]{64}',sha)
        target=base/f
        assert target.resolve().is_relative_to(base.resolve()),f
        assert target.is_file() and hashlib.sha256(target.read_bytes()).hexdigest()==sha,f
check('SHA256SUMS',b)
check('BASELINE-SHA256',root)
q=root/'h3-g29-rehydrate/left32/next360'
src=b/'payload'
files=sorted(p for p in src.rglob('*') if p.is_file())
for f in files:
    dst=q/f.relative_to(src)
    if dst.exists():
        assert dst.read_bytes()==f.read_bytes(),f'local file differs; not overwritten: {dst}'
for f in files:
    dst=q/f.relative_to(src)
    if not dst.exists():
        dst.parent.mkdir(parents=True,exist_ok=True)
        with dst.open('xb') as g, f.open('rb') as r: shutil.copyfileobj(r,g)
print('Verified and restored H3 delta; use the saved continuation runner.')
