"""Use a flat array for unchanged row-major literal matrix entries."""
import re,sys
from pathlib import Path
w=Path(sys.argv[1]); pat=re.compile(r'^def (\w+) : Matrix \(Fin (\d+)\) \(Fin (\d+)\) (ℤ|\(ZMod 1009\)) :=\n  !!\[([^\]]+)\]',re.M)
for mod in sys.argv[2:]:
 s=(w/'src'/(mod+'.lean')).read_text()
 def lit(x):
  name,m,n,r,rows=x.groups()
  nr=[l.split(',') for l in rows.split(';')]
  assert len(nr)==int(m) and all(len(x)==int(n) for x in nr)
  v=[int(x) for row in nr for x in row]
  entry=f'{name}Data.getD (i.val * {n} + j.val) 0'
  term=entry if r=='ℤ' else '('+entry+' : ZMod 1009)'
  typ='ℤ' if r=='ℤ' else 'ℕ'
  assert r=='ℤ' or all(i>=0 for i in v)
  return f'def {name}Data : Array {typ} :=\n  #['+','.join(map(str,v))+f']\n\ndef {name} : Matrix (Fin {m}) (Fin {n}) {r} :=\n  fun i j => {term}'
 s,n=pat.subn(lit,s)
 assert n>0
 (w/'src'/(mod+'Arrays.lean')).write_text(s)
