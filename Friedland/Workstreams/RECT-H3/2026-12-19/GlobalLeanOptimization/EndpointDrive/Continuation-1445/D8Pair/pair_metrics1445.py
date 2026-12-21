from pathlib import Path
import json
logs=Path('log')
out={}
for i in range(2):
 ns=[f'D8PairData{i}1445']+[f'D8Pair{i}Part{k}1445' for k in range(3)]+[
  f'D8PairTail{i}{d}1445' for d in 'AB']+[f'D8Pair{i}Part31445',f'D8PairRow{i}1445',f'D8PairRow{i}Normalized1445']
 covered={ns[j]:count for j,count in [(1,109),(2,109),(3,109),(4,55),(5,55)]}
 rec={}
 for n in ns:
  p=logs/f'{n}.accepted'
  if p.is_file() and p.stat().st_size:
   rec[n]={kind:json.loads((logs/f'{n}.{kind}').read_text().splitlines()[-1]) for kind in ['strict','kernel']}
 stats={'normalized':ns[-1] in rec,'physicalDotRow':ns[-2] in rec,
   'anchorsInCertifiedPartialSums':sum(covered.get(n,0) for n in rec),'accepted':rec}
 for k in ('strict','kernel'):
  stats[k+'SumSeconds']=round(sum(r[k]['wallSeconds'] for r in rec.values()),3)
  stats[k+'PeakKiB']=max((r[k]['peakChildKiB'] for r in rec.values()),default=0)
 if rec:
  stats['firstGuardEntryThroughMostRecentReceiptSeconds']=round(
    max((logs/f'{n}.accepted').stat().st_mtime for n in rec)-min((logs/f'{n}.mem').stat().st_mtime for n in rec),3)
 out[i]=stats
print(json.dumps(out,indent=2))
