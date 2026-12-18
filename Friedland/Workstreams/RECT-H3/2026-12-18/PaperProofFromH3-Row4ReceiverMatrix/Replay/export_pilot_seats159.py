import argparse
import json
from pathlib import Path
a=argparse.ArgumentParser()
a.add_argument('receipt')
a.add_argument('output')
z=a.parse_args()
d=json.loads(Path(z.receipt).read_text())
assert (d['a'],d['b'],d['c'],d['rank'])==(15,66,118,593)
src='''import SplitCyclicSeats159
import SplitRosterPilot158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.Packet
open RectangularH3.EarlyTransport46 Centered.AmbientCharge Matrix
noncomputable section

def next : Equiv.Perm (Fin 15) := finRotate 15

theorem noFixed (g : Fin 15) : next g≠g := by
  fin_cases g <;> decide +kernel

def width (g : Fin 15) := 118-(m g+m (next.symm g))

theorem headFits (g : Fin 15) : m g+m (next.symm g)≤118 := by
  fin_cases g <;> decide +kernel

theorem widthPos (g : Fin 15) : 0<width g := by
  fin_cases g <;> decide +kernel

/-- ASCII packed assignment per actual raw label (A represents seat zero).
Only exterior rows use it; unused labels keep the default position. -/
def packed : Fin 15 → String
'''
for rr in d['receivers']:
    src_seats=[0]*593
    used=set()
    assert rr['e']<=61
    for i,sl in enumerate(rr['slots']):
        for j in [x['eval'] for x in sl['tickets']]+sl['completion']:
            assert j not in used
            used.add(j)
            src_seats[j]=i
    assert len(used)==rr['reserved']+rr['ordinary_completion']
    src+=f'  | ⟨{rr["g"]},_⟩ => '+json.dumps(''.join(chr(65+s) for s in src_seats))+"\n"
src+='''  | _ => ""

def assigned (g : Fin 15) (j : Exterior roster next g) : Fin (width g) :=
  ⟨(((packed g).toUTF8[j.val.val]!).toNat-65) % width g,
    Nat.mod_lt _ (widthPos g)⟩

theorem pilot_third_seat_lift (g : Fin 15) :
    ∃ (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin (width g)) ℂ),
      QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) G ∧
      ∀ j, vecMul (z j.val) G=axis (assigned g j) :=
  specialize_cyclic_third_seats roster next noFixed g (headFits g) (assigned g)

#print axioms pilot_third_seat_lift
end
end RectangularH3.SmallWide.Split159.Pilot
'''
Path(z.output).write_text(src)
