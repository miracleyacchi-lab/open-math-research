import Seven39Prefix
import GF3Wide73940LinkDonor0Geometry
import GF3Wide73940LinkDonor1Geometry
import GF3Wide73940LinkDonor3Geometry

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

def insert4 (rest : Fin 10 → Contacts) (g : Fin 10) : Contacts :=
  match g.val with
  | 0 => GF3Wide73940LinkDonor0.localData.H
  | 1 => GF3Wide73940LinkDonor1.localData.H
  | 2 => GF3Wide73940LinkDonor2.localData.H
  | 3 => GF3Wide73940LinkDonor3.localData.H
  | _ => rest g

theorem first4 (rest : Fin 10 → Contacts) (g : Fin 4) :
    Checked (Fin.castLE (by decide : 4 ≤ 10) g) (insert4 rest (Fin.castLE (by decide) g)) := by
  fin_cases g
  · exact ⟨_, GF3Wide73940LinkDonor0.actual_block0⟩
  · exact ⟨_, GF3Wide73940LinkDonor1.actual_block1⟩
  · exact ⟨_, GF3Wide73940LinkDonor2.actual_block2⟩
  · exact ⟨_, GF3Wide73940LinkDonor3.actual_block3⟩

/-- A single common projected donor matrix, with no conditions on the other six blocks,
    fills all of the first 1584 contact coordinates at once. -/
theorem actual_1584 (rest : Fin 10 → Contacts) :
    Function.Surjective ((N (grouped (insert4 rest))).submatrix
      (rows (by decide : 4 ≤ 10)) id).mulVec :=
  prefix_fill (by decide) _ (first4 rest)

#print axioms first4
#print axioms actual_1584
end RectangularH3.Packed3Fast.Seven39
