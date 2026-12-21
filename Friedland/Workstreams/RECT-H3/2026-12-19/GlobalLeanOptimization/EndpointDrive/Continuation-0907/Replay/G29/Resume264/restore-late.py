from pathlib import Path
import csv, hashlib, shutil
b=Path(__file__).resolve().parent
q=Path.cwd()/'h3-g29-rehydrate/left32/next232'
def h(p): return hashlib.sha256(p.read_bytes()).hexdigest()
for line in (b/'SHA256SUMS').read_text().splitlines():
    sha,path=line.split('  ',1)
    p=b/path
    assert p.resolve().is_relative_to(b) and h(p)==sha,path
for f in ('PRIOR-ACCEPTANCE.tsv','ACCEPTANCE-LATE.tsv'):
    with (b/f).open() as t:
        for row in csv.DictReader(t,delimiter='\t'):
            m=row['module']; s=row['source_sha256']
            assert h(q/row['source_path'])==s,m
            cache=q if f=='PRIOR-ACCEPTANCE.tsv' else b/'payload'
            assert h(cache/'obj'/f'{m}.olean')==row['olean_sha256'],m
            assert (cache/'log'/f'{m}.accepted').read_text().split()==[s,'strict-independent'],m
src=b/'payload'
files=sorted(p for p in src.rglob('*') if p.is_file())
for f in files:
    dst=q/f.relative_to(src)
    if dst.exists(): assert dst.read_bytes()==f.read_bytes(),f'would overwrite differing file: {dst}'
for f in files:
    dst=q/f.relative_to(src)
    if not dst.exists():
        dst.parent.mkdir(parents=True,exist_ok=True)
        with dst.open('xb') as g,f.open('rb') as r: shutil.copyfileobj(r,g)
print('Late delta verified; restore complete.')
