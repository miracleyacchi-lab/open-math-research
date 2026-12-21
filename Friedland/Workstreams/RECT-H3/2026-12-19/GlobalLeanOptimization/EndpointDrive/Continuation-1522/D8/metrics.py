from pathlib import Path
import json,re
log=Path('log'); rec={}
for p in sorted(log.glob('D8Coord*.accepted')):
 n=p.stem
 rec[n]={k:json.loads((log/f'{n}.{k}').read_text().splitlines()[-1]) for k in ('strict','kernel')}
b=[re.fullmatch(r'D8CoordBlock(\d+)to(\d+)1522',n) for n in rec]
readbacks=sum(int(m[2])-int(m[1]) for m in b if m)
out=dict(physical_words=readbacks,packed_rows=readbacks,
         normalized_table='D8CoordPairReceipts1522' in rec,
         reduced_pair_kernel='D8CoordPairCompose1522' in rec,
         pair_reconstruction='D8CoordKernel1522' in rec,
         original_label_checks='D8CoordLabels1522' in rec, results=rec)
for k in ('strict','kernel'):
 out[k+'_seconds']=round(sum(r[k]['wallSeconds'] for r in rec.values()),3)
 out[k+'_peakKiB']=max((r[k]['peakChildKiB'] for r in rec.values()),default=0)
print(json.dumps(out,indent=2))
