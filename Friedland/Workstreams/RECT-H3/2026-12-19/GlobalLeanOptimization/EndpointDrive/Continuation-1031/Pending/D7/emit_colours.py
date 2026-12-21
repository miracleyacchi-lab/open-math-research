#!/usr/bin/env python3
from pathlib import Path
from json import loads
import re
p=Path(__file__).resolve().parent
x=loads((p/'certificate.json').read_text())
s=(p/'Colour.template').read_text().replace('Case3aD9Chart1015','Case3aD7Chart1031').replace('Case3aD9','Case3aD7')
def arr(x): return '#['+','.join(map(arr,x))+']' if isinstance(x,list) else str(x)
for a in x['colours']:
    g=a['colour']
    t=re.sub(r'(?<=[A-Za-z_])0\b',str(g),s)
    t=re.sub(r'raw 0\b',f'raw ({g}:G)',t)
    t=re.sub(r'scaled 0\b',f'scaled ({g}:G)',t)
    t=re.sub(r'\bF\b',f'F{g}',t)
    t=t.replace('local instance',f'abbrev F{g} := F ({g}:G)\n\nlocal instance',1)
    t=re.sub(r'def inverseData'+str(g)+r'[^\n]*',f'def inverseData{g} : Array (Array ℕ) := '+arr(a['inverse']),t)
    t=re.sub(r'def residueData'+str(g)+r'[^\n]*',f'def residueData{g} : Array (Array ℕ) := '+arr(a['minorResidues']),t)
    (p/f'Case3aD7Color{g}Cert1031.lean').write_text(t)
