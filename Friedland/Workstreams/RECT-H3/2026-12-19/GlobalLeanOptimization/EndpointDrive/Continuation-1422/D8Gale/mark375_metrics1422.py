import json,re
from pathlib import Path
d=Path('log')
records={}
pa=re.compile(r'D8GaleArm([XY])375(\d+)to(\d+)1422\.accepted')
for p in sorted(d.glob('D8GaleArm*1422.accepted')):
 m=pa.fullmatch(p.name)
 if not m: continue
 n=p.stem
 records[n]={'axis':m[1],'rows':int(m[3])-int(m[2]),'start':int(m[2]),'end':int(m[3]),
   'strict':json.loads((d/f'{n}.strict').read_text().splitlines()[-1]),
   'kernel':json.loads((d/f'{n}.kernel').read_text().splitlines()[-1])}
c={a:sum(r['rows'] for r in records.values() if r['axis']==a) for a in ('X','Y')}
out={'armRows':c,'outputsCertified':57*sum(c.values()),'perShard':records}
for kind in ('strict','kernel'):
 out[kind+'SumSeconds']=sum(r[kind]['wallSeconds'] for r in records.values())
 out[kind+'PeakKiB']=max((r[kind]['peakChildKiB'] for r in records.values()),default=0)
if records:
 out['firstGuardEntryToLastReceiptSeconds']=max((d/f'{n}.accepted').stat().st_mtime for n in records)-min((d/f'{n}.mem').stat().st_mtime for n in records)
full='D8GaleArmFull3751422'
if (d/f'{full}.accepted').exists():
 out['unionProof']={k:json.loads((d/f'{full}.{k}').read_text().splitlines()[-1]) for k in ('strict','kernel')}
print(json.dumps(out,indent=2))
