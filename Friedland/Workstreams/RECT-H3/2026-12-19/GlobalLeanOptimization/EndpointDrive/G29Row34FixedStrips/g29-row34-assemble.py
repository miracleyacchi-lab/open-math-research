import re
from pathlib import Path
a=Path('/tmp/h3-conn')
def good(n):
 return all((p:=a/'logs'/(n+e)).exists() and 'exit=0' in p.read_text() for e in ['.strict','.kernel'])
pool={46:(4,'G29ActualFrozenTile','plupilotWholeU[j.val]!','literal_plu_pilot_frozen')}
for f in (a/'src').glob('G29Row34Strip*Final.lean'):
 if not good(f.stem):continue
 b,w=map(int,re.fullmatch(r'G29Row34Strip(\d+)N(\d+)Final',f.stem).groups())
 if b in pool and pool[b][0]>=w:continue
 pool[b]=(w,f.stem,f'R34B{b}N{w}.ut j',f'R34B{b}N{w}.physical')
out=[]; b=0
while b in pool:
 w,imp,t,h=pool[b];out.append((b,w,imp,t,h));b+=w
print('verified contiguous row34 entries:',b)
if not out:raise SystemExit(1)
mi=f'G29Row34Prefix{b}'
header='import G29Row34Join\n'+'\n'.join(f'import {imp}' for _,_,imp,_,_ in out)
body=[]
for c,w,imp,t,h in out:
 body.append(f'''private def stripe{c} : Row34Certificate {c} {w} where
  fits := by decide
  upper := fun j => {t}
  equality := {h}
''')
def tree(o):
 if len(o)==1:return 'stripe'+str(o[0][0])
 k=len(o)//2
 return f'(Row34Certificate.join {tree(o[:k])} {tree(o[k:])})'
s=header+'\nnamespace RectangularH3.External.G29\nnoncomputable section\n'+''.join(body)+f'def verifiedRow34Prefix{b} : Row34Certificate 0 {b} := {tree(out)}\n#print axioms verifiedRow34Prefix{b}\nend\nend RectangularH3.External.G29\n'
p=a/'src'/f'{mi}.lean'
if not p.exists():p.write_text(s)
