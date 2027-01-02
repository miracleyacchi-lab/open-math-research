import json,hashlib,subprocess,os
from pathlib import Path
from math import prod
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
root=Path('/tmp/aop-order6-nondominant-small-G-diagnostic')
provider=Path('/tmp/aop-order8-small-G7to12-registry-20270102/provider')
def records(p):return [json.loads(l) for l in p.open()]
def key(row):return (tuple(row[0]),*row[1:])
allrows=records(root/'PAPER-LEFT.jsonl')
assert len(allrows)==len({key(r) for r in allrows})==2466
req={key(r) for r in allrows if r[3]//sum(d-1 for d in r[0])>=8}
assert len(req)==1425
ledger=records(root/'STRUCTURAL/LEDGER.jsonl')
assert len(ledger)==1425 and len({key(r[0]) for r in ledger})==1425 and {key(r[0]) for r in ledger}==req
types=Counter(r[1] for r in ledger);assert types=={'DAG':1389,'unresolved':36}
def verify(row):
    (d,C,n,H),kind,name,*hashes=row
    assert name=='d'+'x'.join(map(str,d))+f'-C{C}-n{n}'
    G=sum(v-1 for v in d);P=prod(d);assert C>=d[-1] and C<P-G and n in (P*C//(G+C),-(-P*C//(G+C))) and P-n==H
    if kind!='DAG':return None
    p=root/'STRUCTURAL'/(name+'.json');v=root/'STRUCTURAL'/(name+'.verify.log')
    assert hashlib.sha256(p.read_bytes()).hexdigest()==hashes[0] and hashlib.sha256(v.read_bytes()).hexdigest()==hashes[1]
    x=json.loads(p.read_bytes());goal=min(P*C,n*(G+C))
    assert x['dimensions']==d+[C] and x['ranks']==[n] and not any(x['aux']) and x['all_requested_exact']
    assert len(x['results'])==1 and x['results'][0]['lower']==x['results'][0]['upper']==goal
    proc=subprocess.run(['python3',str(provider/'frozen/verify.py'),str(provider/'base'),str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
    assert proc.returncode==0,(name,proc.stdout.decode())
    assert proc.stdout==v.read_bytes(),name
    return Counter(r['why'] for r in x['records'].values())
tot=Counter()
with ThreadPoolExecutor(max_workers=2) as ex:
    for i,r in enumerate(ex.map(verify,ledger),1):
        if r is not None:tot.update(r)
        if i%100==0:print('PASS prefix',i,flush=True)
print('PASS exact root partition',types,'h6/7',len(allrows)-len(req))
print('PASS all actual DAG fixed original verifier byte replays',dict(tot))
