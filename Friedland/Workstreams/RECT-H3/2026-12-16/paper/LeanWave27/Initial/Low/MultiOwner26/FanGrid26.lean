import FanClear26
import TailActualGrid

namespace RectangularH3.OneSided.Many.Fan
noncomputable section
open TailPlus (Wide Tail)
variable {m n : ℕ} [NeZero m] {B : Type*} [Fintype B] [DecidableEq B]
  {T : Type*} [Fintype T] [DecidableEq T]

/-- Any mix of old single-owner tail routes and multi-owner fans.
All local slot witnesses use the same label, mark and colour maps.
The usual simultaneous open step precedes the integer lift. -/
theorem slices (hn : 0<n) (g : Wide m n (B × Fin 2 ⊕ T) → Fin m)
    (mark : Labels (Wide m n (B × Fin 2 ⊕ T)) m → Bucket m)
    (hr : ∀ k (i : Fin n), mark (.inl (.inl (k,i)))=k)
    (routes : ∀ k, TailActual.Route k g mark ⊕ Route k g mark) :
    let b := (m+2)*n+2+Fintype.card B*2+Fintype.card T
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let P := Wide m n (B × Fin 2 ⊕ T)
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hb : Fintype.card P = (m+2)*n+2+Fintype.card B*2+Fintype.card T := by
    simp only [P,Wide,Tail,Lot,Bucket,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,add_comm 2 m,add_assoc]
  have hwidth : 2 ≤ Fintype.card P := by rw [hb];omega
  obtain ⟨color,hc,hw⟩ := h_any_parity hwidth s hs
  refine grid_of_slots (NeZero.pos m) hb g mark ?_ color hc s hs lam hl ?_ hw
  · intro k
    exact ⟨.inl (.inl (k,⟨0,hn⟩)),hr k ⟨0,hn⟩⟩
  · intro k
    rcases routes k with t|t
    · exact slot_open _ _ _ _ _ ⟨TailActual.param t,
        TailActual.slot_clear t (hr k) s hs lam hl⟩
    · exact slot_open _ _ _ _ _ ⟨param t, slot_clear t (hr k) s hs lam hl⟩

#print axioms slices
end
end RectangularH3.OneSided.Many.Fan
