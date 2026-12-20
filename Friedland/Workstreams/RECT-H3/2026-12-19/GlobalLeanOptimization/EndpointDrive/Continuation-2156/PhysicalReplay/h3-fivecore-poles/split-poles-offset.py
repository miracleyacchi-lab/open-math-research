"""Separate offset checks by row range without modifying the physical matrices."""
from pathlib import Path
import re,sys
S=Path(sys.argv[1])/'src'
for tag in sys.argv[2:]:
    mod='PolesPacked'+tag+'Offset'
    raw=(S/(mod+'.lean')).read_text()
    name='radial' if tag=='Radial' else tag.lower()
    starts=[raw.index(f'theorem {name}{key} (i' if key not in ['OffsetReadback'] else f'theorem {name}{key} (j')
            for key in ['LeftBounds','RightBounds','OffsetReadback','DotPack']]
    body=raw.index(f'theorem {name}Annihilate')
    base=raw[:starts[0]]
    header='namespace RectH3.Generated.Poles_Reserve\nopen scoped BigOperators\nopen RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed\nset_option maxRecDepth 20000\nset_option maxHeartbeats 20000000\nset_option exponentiation.threshold 512\n'
    tail='end RectH3.Generated.Poles_Reserve\n'
    (S/(mod+'Base.lean')).write_text(base+tail)
    chunks=[]; checks=[]
    for k,start in enumerate(starts):
        block=raw[start: (starts+[body])[k+1]]
        m=re.match(r'theorem (\w+) \((i|j) : Fin (\d+)\) :\s*(.*?) := by',block, re.S)
        key,var,N,prop=m.groups(); n=int(N)
        local=[]
        for at in range(0,n,6):
            size=min(6,n-at); prefix=f'{key}At{at:02d}'; chunk=f'{mod}Chunk{k}_{at:02d}'
            chunks.append(chunk); local.append((prefix,at,size))
            target=re.sub(r'\b'+var+r'\b',f'({prefix}Index {var})',prop)
            proof=f'''import {mod}Base
import Lean.Elab.Tactic.Omega
{header}
def {prefix}Index ({var} : Fin {size}) : Fin {n} := ⟨{at}+{var}.val, by omega⟩
theorem {prefix} ({var} : Fin {size}) : {target} := by
  fin_cases {var} <;> decide +kernel
#print axioms {prefix}
{tail}'''
            (S/(chunk+'.lean')).write_text(proof)
        txt=f'theorem {key} ({var} : Fin {n}) : {prop} := by\n'
        for ix,(prefix,at,size) in enumerate(local):
            last=ix+1==len(local); indent='  ' if last else '    '; front='  ' if last else '  · '
            if not last: txt+=f'  by_cases h{at} : {var}.val < {at+size}\n'
            txt+=front+f'let u : Fin {size} := ⟨{var}.val-{at},by omega⟩\n'
            txt+=indent+f'have he : {prefix}Index u = {var} := by apply Fin.ext; change {at}+({var}.val-{at})={var}.val; omega\n'
            txt+=indent+f'simpa only [he] using {prefix} u\n'
        checks.append(txt)
    (S/(mod+'Split.lean')).write_text(''.join(f'import {c}\n' for c in chunks)+'import Lean.Elab.Tactic.Omega\n'+header+'\n'.join(checks)+raw[body:])
    print(' '.join([mod+'Base']+chunks+[mod+'Split']))
