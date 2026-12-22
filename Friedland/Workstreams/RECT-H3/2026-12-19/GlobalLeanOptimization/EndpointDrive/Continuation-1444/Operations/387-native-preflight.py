"""Conservative native gate: explicit .olean paths + recorded transitive pin surface.

This is a custody check, not a Lean check or a certificate of mathematics.
Separate alternate replay selection; an observed mismatch must not pass.
"""
import csv,hashlib,re,sys
from pathlib import Path
paths, native_frontier, pins_tsv, selected_olean, orig_sources=map(Path,sys.argv[1:])
alternative=paths.read_text().strip().split(':')
roots=list(map(Path,alternative))
hashfn=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
selection={r['module']:r for r in csv.DictReader(selected_olean.open(),delimiter='\t')}
pins={p[0]:p[-1] for s in pins_tsv.read_text().splitlines() if len(p:=s.split('\t'))==3}
native={'ThirdFiniteOverlapRecovered':'7c5913b81bcbe97f74c6aef89cd4edab1c1e2182902de37e68aafff45023cfe8',
'ThirdFiniteAllocationGridResidualNext':'6233b81d58db7bbb3da119b4913fa3707f34cc0b2ef4abe32152d7fc27859fa8',
'ThirdHistoricalNegative387RestoredClosed':'ffb9bee7b65b867ca7225f86e99aca039f09b8448d320f5dac855aa567207812',
'Plateau':'c7fc6689e772842e4ae82a28c444d6e9169eb1481b9f6adf6c19b13353e293e6'}
def imports(t):return set(re.findall(r'^\s*import ([.a-zA-Z0-9_]+)\s*$',t,re.M))
alloc=set()
for m in ('ThirdFiniteAllocationGridResidualNext','ThirdFiniteAllocationGridLatestRestoredNext'):
 alloc |= {x for x in imports((orig_sources/(m+'.lean')).read_text()) if re.fullmatch(r'ThirdAllocA\d+B\d+',x)}
assert len(alloc)==52
known=set(native)|alloc|{n for n in pins if re.fullmatch(r'ThirdAllocA\d+B\d+Residual\d+',n) and re.sub(r'Residual\d+$','',n) in alloc}
known|={r['module'] for r in csv.DictReader(native_frontier.open(),delimiter='\t') if r['module'] not in ('ThirdOfficialAfterRestored387Ends','ThirdHistoricalNegative387Next')}
print('module\texpected\tresolved\tstatus\tpin_source')
ok=True
for m in sorted(known):
 s=selection.get(m,{})
 exp=native.get(m) or s.get('olean_sha256') or pins.get(m)
 p=next((x/(m.replace('.','/')+'.olean') for x in roots if (x/(m.replace('.','/')+'.olean')).is_file()),None)
 observed=hashfn(p) if p else ''
 res='exact' if exp and exp==observed else 'unrecorded-pin' if not exp else 'missing' if not p else 'different-bytes'
 ok&=res=='exact'
 print(m,exp or '',observed,res,'native-387-receipt' if m in native else 'recorded-replay-candidate',sep='\t')
if not ok:sys.exit(2)
