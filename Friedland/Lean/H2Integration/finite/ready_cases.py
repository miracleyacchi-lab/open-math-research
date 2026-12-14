"""Connect exactly the square seeds whose direct numerical imports have passed.
One invocation per work directory. Concurrent builds of the numerical inputs
use the same optional lock when the two checks should not overlap.
"""
import argparse,fcntl,json,subprocess,sys
from pathlib import Path
from group_cases import HERE,ANCHOR,BASE,check_table,formats,hashed
from number_audit import verify

def classify(index,arithmetic,done):
    allkeys=tuple(index['cases'])
    allowed=set(arithmetic['verified'])
    pending=set(arithmetic['pending'])
    if pending & allowed or pending|allowed!=set(index['imports'])-{'PanelSound'}:
        raise ValueError('Inconsistent arithmetic partition')
    if not set(done)<=set(allkeys):raise ValueError('Unexpected seed')
    groups={}
    for key in allkeys:
        spec=index['cases'][key]
        imports=set(spec['imports'])
        parent='PanelSound' if key==ANCHOR else BASE
        if parent not in imports or imports-{parent}-allowed-pending:
            raise ValueError('Unrelated import '+key)
        missing=sorted(imports & pending)
        if key in done and missing:raise ValueError('Incomplete receipt '+key)
        status='joined' if key in done else 'pending' if missing else 'ready'
        groups[key]={'index':spec['index'],'status':status,'missing':missing}
    return groups

def reserved(d):
    jobs={}
    for p in sorted(d.glob('SeedGroup*.group.json')):
        rec=json.loads(p.read_bytes())
        if rec['leanchecker'] is not True:raise ValueError('Unfinished '+p.name)
        for k in rec['inputs']['keys']:
            if k in jobs:raise ValueError('Duplicate '+k)
            jobs[k]=p.name
    if (d/(BASE+'.group.json')).exists():jobs[ANCHOR]=BASE+'.group.json'
    return jobs

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('work','numbers','out'):p.add_argument(arg,type=Path)
    p.add_argument('--run',action='store_true',help='Check ready cases in the project')
    p.add_argument('--segmented',action='store_true',help='Use blocks for panels and weights of new groups')
    p.add_argument('--lock',type=Path)
    p.add_argument('--reserve',nargs='+',default=[],help='Cases assigned to a separate build')
    p.add_argument('--max-cases',type=int,default=61,help='Maximum cases attempted in this invocation')
    p.add_argument('--keep-going',action='store_true',help='After a failed non-anchor case, record the failure and check other independent ready cases')
    p.add_argument('--mixed',type=Path,help='Use the alternate catalog bound by combined.json')
    p.add_argument('--partition',action='store_true',help='Bound row comparisons in the final witness checks')
    a=p.parse_args()
    from band_union import checked_catalog
    d,w=a.work.resolve(),a.numbers.resolve()
    keys,table=formats()
    check_table(d,table)
    if not set(a.reserve)<=set(keys) or a.max_cases<1:raise ValueError('Invalid reservation or batch size')
    cat=checked_catalog(a.mixed)
    ref=cat/'number_sources.json'
    ix=cat/'seed_sources.json'
    index=json.loads(ix.read_bytes())
    if list(index['cases'])!=keys:raise ValueError('Incorrect table ordering')
    original=json.loads((cat/'number_receipts.json').read_bytes())
    command=[sys.executable,'-B',str(HERE/'group_cases.py'),str(d),str(w)]
    attempted=[]
    failures={}
    def report(arithmetic):
        jobs=reserved(d)
        bykey=classify(index,arithmetic,jobs)
        available=[k for k in keys if bykey[k]['status']=='ready' and k not in a.reserve]
        available.sort(key=lambda k:(k!=ANCHOR,table[keys.index(k)][5],index['cases'][k]['bytes']))
        runnable=[k for k in available if k not in failures]
        doc={'mode':'scheduling only','source_catalog':hashed(ref),'seed_catalog':hashed(ix),
             'groups':jobs,'reserved':a.reserve,'eligible':available,'runnable':runnable,
             'attempted_this_run':attempted,'failed_this_run':failures,'cases':bykey}
        tmp=a.out.with_suffix('.tmp')
        tmp.write_text(json.dumps(doc,indent=2)+'\n')
        tmp.replace(a.out)
        print('Group receipts',len(jobs),'eligible',len(available),'missing numbers',len(arithmetic['pending']),flush=True)
        return runnable
    def lock():
        return (a.lock or d/'group-check.lock').open('a+')
    prior=verify(ref,w,original)
    todo=report(prior)
    if not a.run:return
    while todo and len(attempted)<a.max_cases:
        with lock() as gate:
            fcntl.flock(gate,fcntl.LOCK_EX)
            prior=verify(ref,w,prior)
            todo=report(prior)
            if not todo:break
            k=todo[0]
            if k!=ANCHOR and ANCHOR not in reserved(d):raise ValueError('Anchor not ready')
            attempted.append(k)
            try:
                subprocess.run(command+([] if k==ANCHOR else ['--partition' if a.partition else '--segmented' if a.segmented else '--walk',k]),check=True)
            except subprocess.CalledProcessError as exc:
                failures[k]={'returncode':exc.returncode,'reason':'group checker failed; not counted as accepted'}
                todo=report(prior)
                if not a.keep_going or k==ANCHOR or k in reserved(d):
                    raise
                print('Deferred failed independent case',k,exc.returncode,flush=True)
                continue
            if k not in reserved(d):raise ValueError('No completed group '+k)
            todo=report(prior)
    if len(reserved(d))==len(keys):
        with lock() as gate:
            fcntl.flock(gate,fcntl.LOCK_EX)
            subprocess.run(command+['--finish'],check=True)
        print('Check all dependency replays and run the upstream checker separately.',flush=True)
    else:raise SystemExit(1)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    main()
