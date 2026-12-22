"""Match outside-screen survivors to fixed V24 §S receipt paths (no verification)."""
from pathlib import Path
from zipfile import ZipFile
from collections import Counter
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
ROOT=Path(__file__).resolve().parent
ZIP=ROOT.parents[1]/'h3-paper-1140-input/Friedland-V24-Source.zip'
WANT='5ec0549b371e496b3f69171b69ebed100e652fa76ae17002d4a47abf81dc62f9'
assert sha256(ZIP.read_bytes()).hexdigest()==WANT
z=ZipFile(ZIP); ledger='v17/v16/v15/v14/src14/accepted'; raw_ledger=z.read(ledger)
rows={}
for line in raw_ledger.splitlines():
 s=line.decode().split()
 if len(s)<4: continue
 a,b_,c=map(int,s[:3]); rows[a,b_,c]=s[3]
seen=Counter(); examples={}
with redirect_stdout(StringIO()):
 screened=run_path(str(ROOT/'comparison-outer-screen.py'))['out']
for a,b,c,t,r,e,u,q,paper in screened:
 if paper=='V24-7.32:none':continue
 code=rows.get((a,b,c),'missing')
 seen[code]+=1; examples.setdefault(code, (a,b,c,t,r,e,u,q,paper))
print('V24 source zip SHA256',WANT)
print('S ledger',ledger,'SHA256',sha256(raw_ledger).hexdigest(),'unique_rows',len(rows))
for k,n in sorted(seen.items()): print(k,n,*examples[k],sep='\t')
