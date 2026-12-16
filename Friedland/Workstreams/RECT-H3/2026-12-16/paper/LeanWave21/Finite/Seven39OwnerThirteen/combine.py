from pathlib import Path
import re
import sys
p=Path(sys.argv[1])
fs=[p/'Owner12Weak/Seven39Owner12ActualWeak.lean',p/'Seven39WeakOwner/Seven39WeakOwner.lean']
imports=[]; bodies=[]
for f in fs:
    t=f.read_text()
    for m in re.findall(r'^import (\w+)\s*$',t,flags=re.M):
        if m not in imports:
            imports.append(m)
    bodies.append(re.sub(r'^import \w+\s*$', '', t,flags=re.M).strip())
print('\n'.join('import '+m for m in imports))
print('\n\n'.join(bodies))
print("""namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

theorem owner12_actual_here (rest : Fin 10 → Contacts) :
    WeakOwner (grouped (insert5 rest)) 12 :=
  GF3Wide73940Owner12.actual_weak_owner12

theorem terminal_5_13_weak (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 13 ≤ k.val → WeakOwner (grouped (insert5 rest)) k) :
    GridSpan 7 39 40 130 := by
  apply terminal_5_12_weak rest hw
  intro k hk
  by_cases hg : 13 ≤ k.val
  · exact ho k hg
  · have h : k = 12 := Fin.ext (by omega)
    rw [h]
    exact owner12_actual_here rest

#print axioms owner12_actual_here
#print axioms terminal_5_13_weak
end RectangularH3.Packed3Fast.Seven39""")
