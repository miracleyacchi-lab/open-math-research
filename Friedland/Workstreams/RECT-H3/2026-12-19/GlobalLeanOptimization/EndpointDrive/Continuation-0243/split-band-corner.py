from pathlib import Path
import sys
p=Path(sys.argv[1])
for i in map(int,sys.argv[2:]):
 m=f'BandWindow0Row{i}LaRight'
 original=(p/f'{m}.lean').read_text()
 parts=[('01',2,'Fin.castLE (by decide : 2≤5) j'),('23',2,'Fin.castLE (by decide : 4≤5) (Fin.natAdd 2 j)'),('4',1,'Fin.natAdd 4 j')]
 name=f'win0_row{i}LaRight'
 for suff,n,t in parts:
  src=original.replace(name,name+suff).replace('(j : Fin 5)',f'(j : Fin {n})').replace('Fin.natAdd 4 j',f'Fin.natAdd 4 ({t})')
  if n==1: src=src.replace("fin_cases j <;> decide +kernel","fin_cases j; decide +kernel")
  (p/f'{m}{suff}.lean').write_text(src)
 sig=original.split('theorem ',1)[1].split(' := by',1)[0].replace(name,name+'_split')
 ns='RectangularH3.LowDeficit.BAND'
 s=''.join(f'import {m}{suf}\n' for suf,_,_ in parts)+f'namespace {ns}\nopen Matrix\ntheorem {sig} := by\n  fin_cases j\n'
 s+=''.join(f'  · exact {name}{suf} {k}\n' for suf,n,_ in parts for k in range(n))
 s+=f'#print axioms {name}_split\nend {ns}\n'
 (p/f'{m}Merge.lean').write_text(s)
 prev=p/f'BandWindow0Row{i}Split.lean'
 new=p/f'BandWindow0Row{i}Split2.lean'
 new.write_text(prev.read_text().replace(f'import {m}\n',f'import {m}Merge\n').replace(f'exact {name} u',f'exact {name}_split u'))
