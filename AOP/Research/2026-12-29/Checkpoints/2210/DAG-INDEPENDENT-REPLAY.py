import json,hashlib,subprocess,sys
from pathlib import Path
from math import prod
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
D=Path('/tmp/aop-order8-root'); P=Path('/tmp/aop-order8-small-G7to12-registry-20270102/provider'); Q=D/'K5-smalllast-25-35-direct'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows=[json.loads(l) for l in (D/'K5-SMALLLAST-25-35-DIRECT-LEDGER.jsonl').open()]
prev=[(tuple(ds),H,C,n) for ds,C,n,H in map(json.loads,(D/'K5-SMALLLAST-25-35-RESIDUAL-BR-LEFT.jsonl').open())]
assert len(rows)==len(prev)==1516 and len(set(prev))==1516
assert [(tuple(ds),H,C,n) for ds,H,C,n,*_ in rows]==prev
def check(z):
 ds,H,C,n,kind,name,*hashes=z
 A=max(ds);G=sum(d-1 for d in ds);N=prod(ds);J=G-A
 assert len(ds)==6 and sorted(ds)==ds and min(ds)>=2 and 25<=G<=35 and A<4*J and A<=C<=3*G and C<N-G
 assert H==N-n and n in {N*C//(C+G),-(-N*C//(C+G))}
 if kind!='DAG':assert kind=='unresolved';return kind,()
 f=Q/(name+'.json');v=Q/(name+'.verify.log')
 assert [sha(f),sha(v)]==hashes
 x=json.loads(f.read_bytes());assert x['dimensions']==ds+[C] and x['ranks']==[n] and x['aux']==[0]*7 and x['all_requested_exact']
 assert len(x['results'])==1 and x['results'][0]['state']==','.join(map(str,ds+[C]))+';'+str(n)+';0,0,0,0,0,0,0'
 want=min(N*C,n*(G+C));assert all(x['results'][0][k]==want for k in ('lower','upper','expected'))
 p=subprocess.run([sys.executable,str(P/'frozen/verify.py'),str(P/'base'),str(f)],capture_output=True)
 assert p.returncode==0 and p.stdout==v.read_bytes(),(name,p.stderr)
 return kind,tuple(r['why'] for r in x['records'].values())
ct=Counter();rt=Counter()
with ThreadPoolExecutor(max_workers=4) as e:
 for kind,rules in e.map(check,rows):ct[kind]+=1;rt.update(rules)
assert ct=={'DAG':1489,'unresolved':27}
print('PASS exact input sequence 1516, true critical ordinary root types, fixed verifier replay',ct)
print('Rule count including repeated nodes across roots:',rt)
print('Residual:',[z[:4] for z in rows if z[4]!='DAG'])
for f in ('K5-SMALLLAST-25-35-DIRECT-LEDGER.jsonl','K5-SMALLLAST-25-35-RESIDUAL-BR-LEFT.jsonl'):print(f,sha(D/f))
