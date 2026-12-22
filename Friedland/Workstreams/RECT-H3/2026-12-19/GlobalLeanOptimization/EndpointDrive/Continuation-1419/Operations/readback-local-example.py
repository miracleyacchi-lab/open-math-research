#!/usr/bin/env python3
"""Compare public fixed-commit receipt pieces and named proofs to local bytes."""
from concurrent.futures import ThreadPoolExecutor
import csv,hashlib,io,json,re,sys,tarfile,time
from pathlib import Path
from urllib.request import urlopen
r=Path('h3-publish-1419');ref,prefix=sys.argv[1:]
assert re.fullmatch(r'[a-f0-9]{40}',ref) and re.fullmatch(r'[a-zA-Z0-9/_-]+',prefix)
base=f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{ref}/{prefix}/'
def get(k):
 assert not k.startswith('/') and '..' not in k.split('/')
 for j in range(3):
  try:
   with urlopen(base+k,timeout=18) as f:return f.read()
  except (OSError,TimeoutError):
   if j==2:raise
   time.sleep(j+0.4)
def sha(x):return hashlib.sha256(x).hexdigest()
status=(r/'CHECKPOINTS.tsv').read_bytes()
rows=list(csv.DictReader(io.StringIO(status.decode()),delimiter='\t'))
direct=('STATUS.ja.md', 'METRICS.tsv', 'SHA256SUMS', 'OfficialReplay/NEXT.ja.md', 'OfficialReplay/Recovery/EXACT-ALLOC-1419.tsv', 'Verified/Central/X2SameMarkerTwoOwnerH01352.lean', 'Verified/G9/ThirdG9OddNativePairLocal1352.lean', 'Verified/Relink/HigherActualRawGSPacket1732Thin1352.lean')
with ThreadPoolExecutor(max_workers=9) as pool:
 indexes={f:pool.submit(get,f) for f in ('CHECKPOINTS.tsv',)+tuple(x['archive'].removesuffix('.tar.gz')+'.parts.sha256' for x in rows)}
 assert indexes['CHECKPOINTS.tsv'].result()==status
 d={n:pool.submit(get,n) for n in direct}
 plan=[]; blobs={}
 for rec in rows:
  n=rec['archive']; k=n.removesuffix('.tar.gz')+'.parts.sha256'
  xs=indexes[k].result();assert xs==(r/k).read_bytes(),k
  pairs=[z.split() for z in xs.decode().splitlines()]
  plan.append((rec,pairs))
  for _,b in pairs:
   assert b not in blobs
   blobs[b]=pool.submit(get,b)
 receipt_count=0
 for rec,pairs in plan:
  chunks=[]
  for h,n in pairs:
   b=blobs[n].result();assert sha(b)==h,n;chunks.append(b)
  z=b''.join(chunks);assert sha(z)==rec['archive_sha256'],rec['archive']
  with tarfile.open(fileobj=io.BytesIO(z)) as t:
   def read(p):
    q=t.getmember(p);assert q.isfile()
    return t.extractfile(q).read()
   j=json.loads(read('BATCH.json'))
   assert len(j['modules'])==int(rec['receipt_count'])
   for p,h in j['sha256'].items():assert sha(read(p))==h,p
   receipt_count+=len(j['modules'])
 for n,f in d.items():assert f.result()==(r/n).read_bytes(),n
print(f'{len(rows)} seals, {len(blobs)} pieces, {receipt_count} paired receipts; archive and member SHA-256 verified; {len(direct)} direct files byte-identical.')
