#!/usr/bin/env python3
from pathlib import Path
import sys
for triple in sys.argv[1:]:
 a,b,c=map(int,triple.split('-')); g=a+b+c-2;r=(a*b*c+g-1)//g;e=a*b-r
 tag=f'{a}_{b}_{c}'; d='Q'+tag; root='ShortSeed'+tag
 src=Path(f'RedGF2Data{tag}.lean').read_text()
 base='import ReducedRows\nimport ReducedPartsRows\n'+src.split('\n',1)[1]
 base=base[:base.index(f'theorem {d}_parts')] + f'#print axioms {d}_old\nend RectangularH3.QuotientBinary\n'
 Path(root+'Base.lean').write_text(base)
 imports=[]
 for i in range(0,e,4):
  n=root+'Chunk'+str(i//4); imports.append(n)
  text=f'import {root}Base\nnamespace RectangularH3.QuotientBinary\nset_option exponentiation.threshold 8192\nset_option maxRecDepth 16384\nset_option maxHeartbeats 96000000\n'
  for j in range(i,min(i+4,e)):
   text+=f'theorem {d}_p{j} : checkPartsRow {d}_red {a} {b} {r} {j} = true := by rfl\n'
   text+=f'theorem {d}_r{j} : checkReducedRow {d}_red {a} {b} {c} {r} {j} = true := by rfl\n'
  Path(n+'.lean').write_text(text+'end RectangularH3.QuotientBinary\n')
 def join(kind):
  common=f'(D:={d}_red) (a:={a}) (b:={b}) (r:={r})'+(f' (c:={c})' if kind=='reduced' else '')
  prefix=f'{kind}Row'
  proof=f'({prefix}Zero {common})'
  for j in range(e):
   proof=f'({prefix}Step {common} (n:={j}) {proof} {d}_{"p" if kind=="parts" else "r"}{j})'
  return f'assemble{kind.title()} {common} (e:={e}) {proof}'


 text=''.join('import '+i+'\n' for i in imports)+'import ReducedSound\nnamespace RectangularH3.QuotientBinary\nset_option maxRecDepth 16384\nset_option maxHeartbeats 16000000\n'
 text+=f'theorem {d}_parts : checkParts {d}_red {a} {b} {e} {r} = true := {join("parts")}\n'
 text+=f'theorem {d}_proj : checkReduced {d}_red {a} {b} {c} {e} {r} = true := {join("reduced")}\n'
 text+=f'theorem seed_{tag} : GridSpan {a} {b} {c} {r} := reduced_grid (D:={d}_red) (a:={a}) (b:={b}) (c:={c}) (e:={e}) (r:={r}) (by decide) {d}_old {d}_parts {d}_proj\n'
 text+=f'#print axioms seed_{tag}\nend RectangularH3.QuotientBinary\n'
 Path(root+'.lean').write_text(text)
