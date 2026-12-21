"""Local receipt-derived status plus exact pending closure, not proof rechecking."""
import hashlib
from pathlib import Path
import re
W=Path('work')
P='GF5ShardF42772'
def digest(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
verified=set()
for receipt in sorted(W.glob('*.accepted')):
    lines=receipt.read_text().splitlines()
    expected=receipt.stem
    paths=[]
    for l in lines:
        h,p=l.split(maxsplit=1)
        # Restored old receipts may encode absolute staging paths; restore by basename only.
        p=Path(p).name
        q=W/p
        assert q.is_file() and digest(q)==h,(receipt,q)
        paths.append(p)
    assert len(paths)==4,(receipt,paths)
    assert expected+'.olean' in paths and expected+'.lean' in paths,(receipt,paths)
    verified.add(expected)
cs={int(m[1]) for n in verified if (m:=re.fullmatch(P+r'C(\d+)',n))}
c=0
while c in cs: c+=1
print('contiguous C0–'+str(c-1),'later full C:',sorted(cs-set(range(c))))
print('split C43 parts:',sorted(int(m[1]) for n in verified if (m:=re.fullmatch(P+r'C43Part(\d+)v0330',n))))
print('actual S+K verification objects:',','.join(n[len(P):] for n in sorted(verified) if n.startswith(P+'Actual')))
d={P+'ActualInverses0330':('hQS','hD'),P+'ActualRadialPair0330':('hQR','hRad'),P+'ActualDonor0330':('hDonor',),P+'VHG':('hHG',),P+'VHS':('hHS',),P+'VG':('hG',),P+'VOwn':('hOwn',)}
print('actual fields:',','.join(x for k,xs in d.items() if k in verified for x in xs))
print('missing fields:',','.join(x for k,xs in d.items() if k not in verified for x in xs))
print('novel objects eligible for checkpoint:',len(verified))
print('Grid receipt:',P+'Grid' in verified)
