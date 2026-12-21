from pathlib import Path
import json,re
o=Path(__file__).resolve().parent
a={r.stem for r in (o/'log').glob('*.accepted')}
done=set(range(60));exact=rounded=0
for n in sorted(a):
 if m:=re.fullmatch(r'D8SmallFoldPrefixR(\d+)To(\d+)M(\d+)1828Entry',n):
  lo,hi,p=map(int,m.groups())
  assert f'D8SmallFoldPrefixR{lo}To{hi}M{p}1828' in a
  assert not set(range(lo,hi)) & done
  done.update(range(lo,hi));exact+=sum(i+1 for i in range(lo,hi));rounded+=(hi-lo)*p*8
k=next((i for i in range(96) if i not in done),96)
def metric(key):
 vals=[json.loads((o/'log'/f'{n}.{key}').read_text().splitlines()[-1]) for n in sorted(a)]
 return dict(sec=round(sum(m['wallSeconds'] for m in vals),3),peakKiB=max((m['peakChildKiB'] for m in vals),default=0))
w=h=0
for file in (o/'log').glob('guard-*.tsv'):
 d=dict(x.split('\t')[:2] for x in file.read_text().splitlines())
 if 'acquired' in d: w+=float(d['acquired'])-float(d['queued'])
 if 'released' in d: h+=float(d['released'])-float(d['acquired'])
q=dict(first_unaccepted=k,total_exact_lower=1830+exact,new_exact_lower=exact,
       total_rounded=2048+rounded,new_rounded=rounded,
       strict=metric('strict'),independent=metric('kernel'),modules=len(a),wait=round(w,3),hold=round(h,3))
for n in sorted(a):
 if n.startswith('D8SmallActualRows') or n.startswith('D8SmallRows'):q[n]='accepted'
print(json.dumps(q,indent=2))
