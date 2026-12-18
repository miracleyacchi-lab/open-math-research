#!/usr/bin/env python3
"""Prepare selected receiver source from a full pinned single-ticket receipt.
No rank claims: externally compile and independently replay each output.
"""
import argparse,json,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('receipt',type=Path)
p.add_argument('output',type=Path)
p.add_argument('--receiver',action='append',type=int)
p.add_argument('--heavy',choices=['columns','masked'])
p.add_argument('--coverage-dir',type=Path,default=Path('/tmp/h3-w189-coverage'))
p.add_argument('--bank-dir',type=Path,default=Path('/tmp/h3-w189-bank'))
q=p.parse_args()
z=json.loads(q.receipt.read_text())
a,b,c,rank=(z[k] for k in ('a','b','c','rank'))
assert [r['receiver'] for r in z['receivers']]==list(range(a))
fmt=f'A{a}B{b}C{c}'
coverage=q.coverage_dir
bank=q.bank_dir
bundle=Path(__file__).with_name('bundle.py')
q.output.mkdir(parents=True,exist_ok=True)
def call(*args,out=None):
    cmd=[sys.executable,*map(str,args)]
    if out is None: subprocess.run(cmd,check=True)
    else:
        with out.open('w') as f: subprocess.run(cmd,stdout=f,check=True)
metrics=[dict(receiver=r['receiver'], seats=len(r['columns']),
              columns=sum(map(len,r['columns'])),
              masked=sum(v['m'] is None for col in r['columns'] for v in col))
         for r in z['receivers']]
if q.heavy:
    assert not q.receiver
    select=[max(metrics,key=lambda r:(r[q.heavy],r['columns'],r['masked']))['receiver']]
else:
    select=q.receiver if q.receiver is not None else list(range(a))
assert len(set(select))==len(select) and all(0<=g<a for g in select)
call(coverage/'gen_input.py',q.receipt,'--out',q.output,
     *(v for g in select for v in ('--receiver',g)))
for g in select:
    one=q.output/f'R{g}.json'
    one.write_text(json.dumps(dict(z,receivers=[z['receivers'][g]]),separators=(',',':'))+'\n')
    call(bank/'emit_bank_lean.py',one,out=q.output/f'Pilot{fmt}R{g}Bank.lean')
    call(coverage/'gen_middle.py',q.receipt,coverage/'PairedCatalogPilotMiddle190.lean','--receiver',g,
         out=q.output/f'PairedCatalogInput{fmt}MiddleR{g}.lean')
    call(coverage/'gen_pilot_wrappers.py',q.receipt,bank/'PairedCatalogPilotTags191.lean',
         coverage/'PairedCatalogPilotReceiver190.lean','--receiver',g,'--output',q.output)
    call(bundle,q.output,q.output,g,a,b,c,'--share-raw')
print(json.dumps(dict(format=[a,b,c,rank],total_seats=sum(r['seats'] for r in metrics),
                      selected=[metrics[g] for g in select]),indent=2))
