import re
from pathlib import Path
base=Path('h3-restored-v4/.lake/packages')
packages=[(d, d/'.lake/build/lib/lean') for d in base.iterdir() if d.is_dir()]
def walk(mods):
    seen={}
    while mods:
        m=mods.pop()
        if m in seen: continue
        p=Path(*m.split('.'))
        for src, obj in packages:
            f=src/p.with_suffix('.lean')
            if f.exists():
                of=obj/p.with_suffix('.olean')
                seen[m]=of.stat().st_size if of.exists() else 0
                for line in f.read_text().splitlines():
                    match=re.match(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',line)
                    if match: mods.append(match.group(1))
                break
    return seen
old=walk(['Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis','Mathlib.Algebra.MvPolynomial.Funext'])
new=walk(['Mathlib.RingTheory.MvPolynomial.Basic','Mathlib.LinearAlgebra.Dimension.Finite','Mathlib.Algebra.MvPolynomial.Funext'])
for k,d in [('old',old),('new',new),('old-only',{m:old[m] for m in old.keys()-new.keys()}),('new-only',{m:new[m] for m in new.keys()-old.keys()})]:
 print(k, len(d), sum(d.values()), 'bytes')
 if k.endswith('-only'): print('\n'.join(sorted(d)))
