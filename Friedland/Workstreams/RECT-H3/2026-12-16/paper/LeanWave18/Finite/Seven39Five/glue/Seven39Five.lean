import Seven39Owners
import Seven39Terminal
import GF3Wide73940LinkDonor4Geometry

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

def insert5 (rest : Fin 10 → Contacts) (g : Fin 10) : Contacts :=
  if g.val = 4 then GF3Wide73940LinkDonor4.localData.H else insert4 rest g

theorem first5 (rest : Fin 10 → Contacts) (g : Fin 5) :
    Checked (Fin.castLE (by decide : 5 ≤ 10) g) (insert5 rest (Fin.castLE (by decide) g)) := by
  by_cases hg : g.val=4
  · have hg4 : g=4 := Fin.ext hg
    subst g
    exact ⟨_,GF3Wide73940LinkDonor4.actual_block4⟩
  · have ht : (Fin.castLE (by decide : 5 ≤ 10) g).val ≠ 4 := hg
    rw [insert5,if_neg ht]
    exact first4 rest ⟨g.val,by omega⟩

theorem actual_1980 (rest : Fin 10 → Contacts) :
    Function.Surjective ((N (grouped (insert5 rest))).submatrix
      (rows (by decide : 5 ≤ 10)) id).mulVec :=
  prefix_fill (by decide) _ (first5 rest)

theorem terminal_after_five (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k, Owner (grouped (insert5 rest)) k) : GridSpan 7 39 40 130 := by
  apply terminal (insert5 rest) _ ho
  intro g
  by_cases hg : g.val<5
  · exact first5 rest ⟨g.val,hg⟩
  · have he : insert5 rest g = rest g := by
      fin_cases g <;> first | rfl | exact False.elim (hg (by decide))
    rw [he]
    exact hw g (by omega)

#print axioms first5
#print axioms actual_1980
#print axioms terminal_after_five

theorem placed5 (rest : Fin 10 → Contacts) :
    insert5 rest = insert4 (insert5 rest) := by
  funext g
  fin_cases g <;> rfl

/-- The only remaining numerical inputs are the five indicated donor identities
    and the owner-pivot checks for slices 11 through 39. -/
theorem terminal_5_11 (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 11 ≤ k.val → Owner (grouped (insert5 rest)) k) : GridSpan 7 39 40 130 := by
  apply terminal_after_five rest hw
  intro k
  by_cases hn : 11 ≤ k.val
  · exact ho k hn
  · rw [placed5 rest]
    exact owners11 (insert5 rest) ⟨k.val,by omega⟩

#print axioms terminal_5_11
end RectangularH3.Packed3Fast.Seven39
