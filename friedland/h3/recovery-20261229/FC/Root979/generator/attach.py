from collections import defaultdict
from pathlib import Path
S=defaultdict(list)
for t in open('dpindex'):
 a,b,n,_,_,m=t.split()
 S[int(a)].append((int(b),int(n),m))
for start,end in [(25,29),(30,35),(36,41),(42,47)]:
 imports=['import Join965']
 chunks=[]
 for a in range(start,end+1):
  imports += [f'import UP{a}',f'import LO{a}']
  imports += ['import '+m for m in sorted(set(m for x,n,m in S[a]))]
  expr=''
  for x,n,m in reversed(S[a]):
   h=f'(batch dx{a}_{x} up{a}_{x} lo{a}_{x})'
   if expr: expr=f'(combine (a:={a}) (b:={x}) (p:={n}) (q:={440-x-n}) {h}\n    {expr})'
   else:
    assert x+n==440
    expr=h
  chunks.append(f'theorem band{a} : Window {a} {4*a} {440-4*a} :=\n    {expr}\n#print axioms band{a}')
 Path(f'Bands{start}.lean').write_text('\n'.join(imports+[Path('head').read_text(),'open FCCheck']+chunks+['end RectangularH3.Upper.Ridge.FC','']))
