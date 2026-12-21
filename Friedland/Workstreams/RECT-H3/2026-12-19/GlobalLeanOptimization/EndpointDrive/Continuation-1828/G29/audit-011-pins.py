from pathlib import Path
import hashlib,re
p=Path('h3-g29-rehydrate')
q=Path('h3-g29-residual-input-manifests-1104')
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
print('module\tsource\tsource_SHA256\tobject_SHA256\tstrict\tkernel\tstatus')
mods=['G29Small01Peel1','G29Small01Tail1','G29TemporalBatch011A0','G29Small01Words1','G29Small01Words1Exec','G29Small01Words1RangeJoin']
mods += [f'G29Small01Words1Receipt{j}{suffix}' for j in range(5) for suffix in ['']+[f'Part{k}' for k in range(4)]]
for m in mods:
 b=p/'log'/m
 digest,status=Path(f'{b}.accepted').read_text().split()
 c=next(f for o in ('src','pending-physical','bank1-first','arithmetic-input')
  if (f:=p/o/(m+'.lean')).is_file() and h(f)==digest)
 s,k=[Path(f'{b}.{e}').read_text().strip() if Path(f'{b}.{e}').is_file() else '-' for e in ['strict','kernel']]
 assert 'exit=0' in s and (status=='restore-only' or (status=='strict-independent' and 'exit=0' in k))
 if 'Receipt' in m:
  lo,n=map(int,re.search(r'theorem wordReceipt[0-9A-Za-z]+ : checkWordRange (\d+) (\d+)\s*=\s*true',c.read_text()).groups())
  j=int(re.search('Receipt(\\d+)',m)[1])
  if 'Part' in m:assert (lo,n)==(64*j+16*int(m[-1]),16)
  else: assert (lo,n)==(64*j,64)
 print(m,c,digest,h(p/'obj'/(m+'.olean')),s,k,status,sep='\t')
a=q/'anchor-source/G29TemporalBatch011A0.lean'
assert h(a)==h(p/'src/G29TemporalBatch011A0.lean')
for name in ('physical_01.json','split_0_1_1.json'):
 f=q/'arithmetic-input'/name
 assert h(f)==h(p/'arithmetic-input'/name)
 print(name,f,h(f),'-','-','-','original data pin',sep='\t')
assert not (p/'log/G29Small01Words1All.accepted').exists()
assert not any((p/'log'/f'G29Small01Words1Receipt{j}.accepted').exists() for j in range(5,17))
