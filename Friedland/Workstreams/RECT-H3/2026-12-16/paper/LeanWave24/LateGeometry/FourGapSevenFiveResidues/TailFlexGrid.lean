import TailFlexClear

namespace RectangularH3.OneSided.Many.TailFlex
open TailPlus (Tail Wide)
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]

theorem slices (hn : 0<n) (h : m ≤ 2*n)
    (g : Wide m n T → Fin m) (mark : Labels (Wide m n T) m → Bucket m)
    (hg : ∀ i, g (.inl i) = group i)
    (hr : ∀ k (i : Fin n), mark (.inl (.inl (k,i)))=k)
    (routes : ∀ k, Route h k g mark) :
    let b := (m+2)*n+2+Fintype.card T
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let P := Wide m n T
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hb : Fintype.card P = (m+2)*n+2+Fintype.card T := by
    simp only [P,Wide,Tail,Lot,Bucket,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,add_comm 2 m,add_assoc]
  have hwidth : 2 ≤ Fintype.card P := by rw [hb];omega
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  refine grid_of_slots (NeZero.pos m) hb g mark ?_ color hc s hs lam hl ?_ hw
  · intro k
    exact ⟨.inl (.inl (k,⟨0,hn⟩)),hr k ⟨0,hn⟩⟩
  · intro k
    exact slot_open _ _ _ _ _ ⟨param (routes k),slot_clear (routes k) hg (hr k) s hs lam hl⟩

#print axioms slices
end
end RectangularH3.OneSided.Many.TailFlex
