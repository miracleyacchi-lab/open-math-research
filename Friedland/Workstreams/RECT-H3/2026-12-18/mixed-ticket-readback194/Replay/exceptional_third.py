#!/usr/bin/env python3
"""Read pinned NEAR12 receipts; emit third projections and unmasked origins
for exactly the mixed-ticket receivers, without asserting any middle rank."""
import argparse,json,subprocess,sys,tempfile
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('repo',type=Path)
p.add_argument('out',type=Path)
p.add_argument('--coverage-dir',type=Path,default=Path('/tmp/h3-w189-coverage'))
args=p.parse_args()
sys.path.insert(0,str(args.coverage_dir))
from paired_roster_catalog155 import read_pin,receipts

pinned,cases,ns=read_pin(args.repo)
args.out.mkdir(parents=True,exist_ok=True)
audit=[]
for a,b,t in cases:
    T=receipts(pinned,a,b,t,ns)
    c,r=T['c'],T['rank']
    fmt=f'A{a}B{b}C{c}'
    m=T['owner_counts']
    start=[sum(m[:i]) for i in range(a)]
    owner=[i for i,v in enumerate(m) for _ in range(v)]
    out=[]
    for rec in T['receivers']:
        g=rec['g']
        cols=[]
        affected=[]
        for j,S in enumerate(rec['slots']):
            if sum(tk['combination'] is not None for tk in S['tickets'])>=2:
                affected.append(j)
            completion=[dict(m=q,e=q) for q in S['completion']]
            row=[]
            for tk in S['tickets']:
                e=tk['eval']
                row.extend(dict(m=q,e=e) for q in [e,*tk['pure']])
                if tk['combination'] is not None:
                    row.extend(dict(m=None,e=e) for _ in range(tk['combination']['dimension']))
            # Keep the actual ticket-first order used by the overlap proofs.
            # Ordinary seats retain the catalog bank's completion-first order.
            row=row+completion if j in affected else completion+row
            assert len(row)==rec['K']
            assert all(owner[q['e']] not in {g,(g-1)%a} for q in row)
            cols.append(row)
        if affected:
            out.append(dict(receiver=g,width=rec['K'],columns=cols))
            audit.append(dict(format=[a,b,c,r],receiver=g,two_ticket_seats=affected,
                              slots=len(cols),columns=sum(map(len,cols)),masked=sum(q['m'] is None for row in cols for q in row)))
    if not out:
        continue
    assert len({q['receiver'] for q in out})==len(out)
    data={k:T[k] for k in ('commit','python_sha256','a','b','c','rank','owner_counts','data','offset')}
    data.update(start=start,receivers=out)
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        mfile=d/'receipt.json'
        mfile.write_text(json.dumps(data,separators=(',',':'))+'\n')
        subprocess.run([sys.executable,args.coverage_dir/'gen_input.py',mfile,'--out',d],check=True)
        # Use the existing common input modules, byte-identical apart from
        # the JSON hash in their documentation. Never mint a second roster.
        dst=args.out/fmt; dst.mkdir(exist_ok=True)
        for q in out:
            g=q['receiver']
            for suffix in [f'R{g}',f'RawR{g}']:
                f=d/f'PairedInput{fmt}{suffix}.lean'
                (dst/f.name).write_bytes(f.read_bytes())
        (dst/'THIRD-INPUT.json').write_bytes(mfile.read_bytes())
assert len(audit)==20 and sum(len(q['two_ticket_seats']) for q in audit)==28
(args.out/'SCOPE.json').write_text(json.dumps(audit,indent=2)+'\n')
print(len(audit),sum(q['slots'] for q in audit),sum(q['columns'] for q in audit))
