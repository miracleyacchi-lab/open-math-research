import collections,hashlib,json,sys
from pathlib import Path
p=Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/h3-paired-general186/middle/PairedOrdinary186.json').read_bytes()
assert hashlib.sha256(p).hexdigest()=='28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd'
d=json.loads(p); assert (d['a'],d['b'],d['c'],d['rank']) == (16,71,131,689)
rows=[]
unit=[]
count=collections.Counter()
for s,c in enumerate(d['receivers'][0]['slots']):
 R=[(x,x) for x in c['completion']]
 for t in c['tickets']:
  ev=t['eval']; R += [(ev,ev)] + [(x,ev) for x in t['pure']]
  if t['combination'] is not None:
   R.extend((None,ev) for _ in range(t['combination']['dimension']))
 assert len(R)==28
 if all(m is not None for m,e in R): unit.append(s)
 count['combination'] += sum(m is None for m,e in R)
 count['ordinary_or_pure'] += sum(m is not None for m,e in R)
 rows.append(R)
assert len(rows)==44 and len(unit)==32
parts=['import PairedOrdinaryRecognize187\n\nnamespace RectangularH3.SmallWide.Paired186.Ordinary\n']
parts += ['def rawReceipt0 (s : Fin 44) : List (Option ℕ) := match s.val with\n']
for s,R in enumerate(rows):
 parts += [f'  | {s} => ['+','.join('none' if m is None else f'some {m}' for m,e in R)+']\n']
parts += ['  | _ => []\n\ndef unitSlots0 (s : Fin 32) : Fin 44 :=\n',
          '  ( #['+','.join(map(str,unit))+'] : Array (Fin 44))[s.val]!\n',
          '\nend RectangularH3.SmallWide.Paired186.Ordinary\n']
Path('PairedOrdinaryRawData187.lean').write_text(''.join(parts))
print(dict(count),unit)
