import AxisPivotSelect
import AxisFractionGrid
import PairedTransport

/-! A full pivot block without requiring all of its marked points to be columns
of one coordinate slice. The injective marking is transported, not postulated. -/
namespace RectangularH3.AxisGraph.Pivot
open Gale Nodal
variable {a b q d R : ℕ}

theorem pool_size (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hL : L a b=d*q+1) (hR : a*b=R+(L a b+d)) : d*(q+1)+d ≤ R := by
  have h : a*b+16=(a-4)*(b-4)+4*(a+b) := by
    conv_lhs => rw [show a=a-4+4 by omega,show b=b-4+4 by omega]
    rw [show a+b=(a-4)+(b-4)+8 by omega]
    ring
  have hq' := Nat.mul_le_mul_left d hq
  rw [Nat.mul_comm d 3] at hq'
  unfold L at *
  rw [Nat.mul_add,mul_one]
  omega

theorem block (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hN : q+(d+1) ≤ b) (hL : L a b=d*q+1) (hR : a*b=R+(L a b+d)) (hbR : b ≤ R) :
    Block a b R (d*(q+1)+1) d := by
  classical
  obtain ⟨z,hf,hD,hO⟩ := prepared ha hb hd hq hN hL hR hbR
  let p : Fin R := ⟨0, by omega⟩
  obtain ⟨e,he⟩ := select hd (pool_size ha hb hd hq hL hR) p z (hf p) hD hO
  let idx : Fin (d*(q+1)+1) ≃ Fan d (Group q) := Fintype.equivOfCardEq (by simp [Fan,Group])
  intro s
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair s (e ∘ idx)
    s.injective (e.injective.comp idx.injective)
  have hmark : σ.symm ∘ (e ∘ idx) = s := funext fun i => σ.symm_apply_eq.mpr (hσ i).symm
  have H := gale_relabel (Equiv.refl _) (Equiv.refl _) σ (gale_reindex idx he)
  rw [hmark] at H
  exact ⟨_,_,_,H⟩

#print axioms block
end RectangularH3.AxisGraph.Pivot
