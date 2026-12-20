from pathlib import Path
import re,sys
w=Path(sys.argv[1])
s=(w/'src/Poles_ReserveRows.lean').read_text()
pre,body=s.split('namespace RectH3.Generated.Poles_Reserve\n',1)
body=body.rsplit('end RectH3.Generated.Poles_Reserve',1)[0]
parts=re.split(r'(?=^def (?:aug[0-5]Added|batch[0-1]M)\b)',body,flags=re.M)
names=['Poles_ReserveRadial']+[f'Poles_ReserveAug{i}' for i in range(6)]+['Poles_ReserveBatch0','Poles_ReserveBatch1']
assert len(parts)==len(names)
for i,(m,x) in enumerate(zip(names,parts)):
 deps=[] if i==0 else ['Poles_ReserveRadial'] if i<=6 else names[(1 if i==7 else 4):(4 if i==7 else 7)]
 imports=''.join(f'import {d}\n' for d in deps)
 k=re.findall(r'^theorem (\w+)',x,flags=re.M)
 x=re.sub(r'^open Matrix\n','',x,flags=re.M)
 (w/'src'/f'{m}.lean').write_text(imports+pre+'namespace RectH3.Generated.Poles_Reserve\nopen Matrix\n'+x+'\n'+''.join(f'#print axioms {t}\n' for t in k)+'end RectH3.Generated.Poles_Reserve\n')
