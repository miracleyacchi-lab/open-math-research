import Seven39Owner12
import DonorForcesProjection
import OwnerSectionFromSurj

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

def WeakOwner (H : Contacts) (k : Fin 40) : Prop :=
  ∃ (S : Mat 143 99) (B : Mat 145 143),
    H k * G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90)) = 0 ∧
    flatCols (G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90))) S * B = 1

theorem upgrade_owner (H : Contacts) (k : Fin 40) (h : WeakOwner H k)
    (hH : Function.Surjective (H k).mulVec) : Owner H k := by
  obtain ⟨S,B,hA,hB⟩ := h
  obtain ⟨T,C,hT,hC⟩ := section_from_surj_and_full _ _ S B hA hB hH
  exact ⟨T,C,hA,hT,hC⟩

theorem full_incidence_after_five (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g)) :
    Function.Surjective (N (grouped (insert5 rest))).mulVec := by
  apply all_blocks
  intro g
  by_cases hg : g.val<5
  · exact first5 rest ⟨g.val,hg⟩
  · have he : insert5 rest g = rest g := by
      fin_cases g <;> first | rfl | exact False.elim (hg (by decide))
    rw [he]
    exact hw g (by omega)

/-- The 28 remaining owners need no separate section-identity multiplication. -/
theorem terminal_5_12_weak (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 12 ≤ k.val → WeakOwner (grouped (insert5 rest)) k) :
    GridSpan 7 39 40 130 := by
  apply terminal_5_12 rest hw
  intro k hk
  have hD := full_incidence_after_five rest hw
  apply upgrade_owner _ k (ho k hk)
  exact donor_forces_H_surjective (a:=7) (b:=39) Z _ G finSumFinEquiv hD k

#print axioms terminal_5_12_weak
end RectangularH3.Packed3Fast.Seven39
