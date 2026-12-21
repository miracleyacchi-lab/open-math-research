from pathlib import Path
import json
p=Path(__file__).parent
tot=[]
for q in sorted(p.glob('[0-9]*')):
 a=[]
 for rc in sorted((q/'log').glob('*.accepted')):
  n=rc.stem
  s,k=[json.loads((q/'log'/f'{n}.{t}').read_text().splitlines()[-1]) for t in ('strict','kernel')]
  assert s['exit']==k['exit']==0
  a.append((n,s['wallSeconds'],k['wallSeconds'],s['peakChildKiB'],k['peakChildKiB']))
 state='source_only' if not a else 'partial'
 if any(x[0].startswith('D8GaleArmFull') for x in a): state='all_physical_coefficients'
 if any(x[0].startswith('D8MarkNormComplete') for x in a): state='all_normalized'
 if any(x[0].startswith('D8ActualKernel') for x in a): state='physical_arm_kernel_containment'
 (q/'ACCEPTANCE.tsv').write_text('module\tstrict_s\tkernel_s\tstrict_peakKiB\tkernel_peakKiB\n'+'\n'.join('\t'.join(map(str,r)) for r in a)+('\n' if a else ''))
 tot.append((q.name,len(a),len((q/'MODULES.txt').read_text().splitlines()),state,round(sum(x[1] for x in a),3),round(sum(x[2] for x in a),3),max([x[3] for x in a] or [0]),max([x[4] for x in a] or [0])))
s='mark\tstrict_K\ttarget_modules\tphysical_state\tstrict_s\tkernel_s\tstrict_peakKiB\tkernel_peakKiB\n'+'\n'.join('\t'.join(map(str,x)) for x in tot)+'\n'
(p/'MARK-LEDGER.tsv').write_text(s); print(s)
