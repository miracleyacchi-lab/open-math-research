import A4TwinAnchor
import A4TwinRows
import Mathlib.Tactic.Linarith

namespace RectangularH3.OneSided.Twin
open scoped Nat
noncomputable section

theorem second_gap_rank (b : ℕ) (hb : 4 ≤ b) :
    expected 4 b (b+4) = 2*b+2 := by
  unfold expected
  have den : 4+b+(b+4)-2 = 2*b+6 := by omega
  rw [den]
  have hpos : 0 < 2*b+6 := by omega
  have hi : 4*b*(b+4) ≤ (2*b+6)*(2*b+2) := by nlinarith
  have hlo : (2*b+6)*(2*b+1) < 4*b*(b+4) := by nlinarith
  have hA := (_root_.ceilDiv_le_iff_le_mul hpos).mpr hi
  have hB : ¬ (4*b*(b+4)) ⌈/⌉ (2*b+6) ≤ 2*b+1 :=
    fun h => (not_le_of_gt hlo) ((_root_.ceilDiv_le_iff_le_mul hpos).mp h)
  omega

theorem four_slices (n : ℕ) (hn : 0<n) :
    GridSpan 4 (4*n) (4*n+4) (2*(4*n)+2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let P := Quad (Fin n)
  let e : Fin 2 × Fin 2 ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let recv : Fin 4 → Fin n → P := fun k i => ((e.symm k).1,(e.symm k).2,i)
  let mark : Labels P → Fin 4 := Sum.elim (fun p => e (p.1,p.2.1)) (fun _ => 0)
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ h => se.injective (Fin.ext (Nat.cast_injective h))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hb : Fintype.card P = 4*n := by simp [P,Quad,Fintype.card_prod];omega
  refine grid_of_blocks hb Prod.fst recv mark ?_ Prod.fst ?_ s hs lam hl ?_
    ⟨evenHParam,even_h_witness s hs⟩
  · intro k i; simp [mark,recv]
  · intro d;exact ⟨(d,0,⟨0,hn⟩),rfl⟩
  · intro k;exact receiver_open (e.symm k).1 (e.symm k).2 s hs lam hl

theorem second_gap_four (b : ℕ) (hb : 4≤b) (hd : 4 ∣ b) :
    GridSpan 4 b (b+4) (expected 4 b (b+4)) := by
  rw [second_gap_rank b hb]
  obtain ⟨n,rfl⟩ := hd
  exact four_slices n (by omega)

#print axioms second_gap_rank
#print axioms second_gap_four
end
end RectangularH3.OneSided.Twin
