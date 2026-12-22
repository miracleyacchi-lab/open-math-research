#!/usr/bin/env python3
"""Reassemble verified archive pieces received from a fixed public commit.
This runs no Lean and never downloads an unpinned URL.
"""
import concurrent.futures,csv,hashlib,io,json,re,sys,tarfile,time
from pathlib import Path
from urllib.request import urlopen
root=Path('h3-publish-1328')
ref,prefix=sys.argv[1:]
assert re.fullmatch('[a-f0-9]{40}',ref) and re.fullmatch('[a-zA-Z0-9/_-]+',prefix)
base=f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{ref}/{prefix}/'
sha=lambda data:hashlib.sha256(data).hexdigest()
def get(name):
    assert not name.startswith('/') and '..' not in name.split('/')
    for n in range(3):
        try:
            with urlopen(base+name,timeout=18) as r:return r.read()
        except (OSError, TimeoutError):
            if n==2:raise
            time.sleep(0.3*(n+1))
m=(root/'CHECKPOINTS.tsv').read_bytes()
assert get('CHECKPOINTS.tsv')==m
plans=[]
for line in csv.DictReader(io.StringIO(m.decode()),delimiter='\t'):
    name=line['archive']
    index=name.removesuffix('.tar.gz')+'.parts.sha256'
    b=get(index)
    assert b==(root/index).read_bytes(),index
    plans.append((name,line['archive_sha256'],line['receipt_count'],[x.split() for x in b.decode().splitlines()]))
def chk(row):
    h,n=row
    b=get(n)
    assert sha(b)==h,n
    return b
n_parts=0; total=0
with concurrent.futures.ThreadPoolExecutor(max_workers=7) as w:
    for name,expected,count,parts in plans:
        obj=b''.join(w.map(chk,parts))
        assert sha(obj)==expected,name
        with tarfile.open(fileobj=io.BytesIO(obj)) as a:
            def read(n):
                entry=a.getmember(n);assert entry.isfile(),n
                return a.extractfile(entry).read()
            cert=json.loads(read('BATCH.json'))
            assert len(cert['modules'])==int(count)
            for n,h in cert['sha256'].items():assert sha(read(n))==h,n
        n_parts+=len(parts);total+=int(count)
    files=('STATUS.ja.md', 'METRICS.tsv', 'SHA256SUMS', 'OfficialReplay/ROUTE-1328.ja.md', 'OfficialReplay/Recovery/EXACT-ALLOC-PINS.tsv', 'Verified/Relink/P37ConsumeBothWitnesses1328.lean', 'Audit/CENTERED-157-CUT-CHAIN.tsv', 'Verified/Central/X2NearTaggedRho1237.lean')
    for n,b in zip(files,w.map(get,files)):assert b==(root/n).read_bytes(),n
print(f'{len(plans)} seals, {n_parts} pieces, {total} paired receipts; all archive member SHA-256 match. Confirmed {len(files)} direct files.')
