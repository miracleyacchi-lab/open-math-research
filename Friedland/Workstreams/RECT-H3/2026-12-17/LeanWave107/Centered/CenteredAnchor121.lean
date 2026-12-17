import CenteredPhysical118

/-! Sparse pivots certify independence of pure products and moving tail
combinations at once. Only the chosen anchors must be disjoint. -/
namespace RectangularH3.Centered
open Packet Matrix
noncomputable section
variable {m n k d b : ℕ}

theorem sum_axis_eval (T : Fin d → Coords m) (i : Fin d) :
    rowMap T (axis i) = T i := by
  change (∑ j, (axis i j) • T j) = _
  simp [axis,ite_smul]

theorem right_at {t : ℕ} (M : Matrix (Fin m) (Fin t) ℂ)
    (z : Fin d → Fin m) (w : Coords d) :
    vecMul (rowMap (fun j => axis (z j)) w) M = rowMap (fun j => M (z j)) w := by
  funext i
  change vecMul (∑ j, w j • axis (z j)) M i = (∑ j, w j • M (z j)) i
  simp only [vecMul_apply_eq_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [axis,mul_ite,ite_mul]

/-- Eager assignment of the exact k columns that correct a charge.
These k raw columns are not treated as k independent derivative outputs. -/
structure Pivot (anchor : Fin n ↪ Fin m) (i : Fin n) (k d : ℕ) where
  pick : Fin d ↪ Fin m
  scale : Fin d → ℂ
  chosen : Fin d
  at_i : pick chosen = anchor i
  unit : scale chosen ≠ 0
  other : Fin k ↪ Fin d
  safe : ∀ j l, pick (other j) = anchor l → scale (other j) = 0

namespace Pivot
variable {anchor : Fin n ↪ Fin m} {i : Fin n} (P : Pivot anchor i k d)

def output : Coords d →ₗ[ℂ] Coords m :=
  rowMap (fun j => P.scale j • axis (P.pick j))

def debt (Z : Matrix (Fin m) (Fin k) ℂ) : Coords d →ₗ[ℂ] Coords k :=
  rowMap (fun j => Z (P.pick j))

theorem output_action (Y : Matrix (Fin m) (Fin b) ℂ) (u : Coords d) :
    vecMul (P.output u) Y = ∑ j, u j • P.scale j • Y (P.pick j) := by
  have he : P.output u = rowMap (fun j => axis (P.pick j)) (fun j => u j * P.scale j) := by
    change (∑ j, u j • P.scale j • axis (P.pick j)) = ∑ j, (u j * P.scale j) • axis (P.pick j)
    simp only [mul_smul]
  rw [he,right_at]
  change (∑ j, (u j * P.scale j) • Y (P.pick j)) = _
  simp only [mul_smul]

theorem pay (Z : Matrix (Fin m) (Fin k) ℂ) (hz : Spark Z) (v : Coords k) :
    ∃ u, P.debt Z u = v ∧ ∀ l, P.output u (anchor l) = 0 := by
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr (hz (P.other.trans P.pick)) v
  let u := ∑ j, w j • axis (P.other j)
  refine ⟨u,?_,?_⟩
  · unfold u debt
    rw [map_sum]
    simp_rw [map_smul,sum_axis_eval]
    dsimp only at hw
    rw [←hw,expand_rows]
    rfl
  intro l
  unfold u output
  rw [map_sum]
  simp_rw [map_smul,sum_axis_eval]
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : P.pick (P.other j) = anchor l
  · simp [P.safe j l h]
  simp [axis,h]

theorem realize (Z : Matrix (Fin m) (Fin k) ℂ) (hz : Spark Z) :
    ∃ u, P.debt Z u = 0 ∧ ∀ l, P.output u (anchor l) = if i = l then 1 else 0 := by
  let v := (P.scale P.chosen)⁻¹ • axis P.chosen
  obtain ⟨w,hw,hzero⟩ := P.pay Z hz (-P.debt Z v)
  refine ⟨v+w,by rw [map_add,hw,add_neg_cancel],?_⟩
  intro l
  rw [map_add,Pi.add_apply,hzero,add_zero]
  unfold v output
  rw [map_smul,sum_axis_eval,inv_smul_smul₀ P.unit,P.at_i]
  simp only [axis,anchor.injective.eq_iff]
end Pivot

theorem anchor_onto (A : Matrix (Fin n) (Fin m) ℂ) (anchor : Fin n ↪ Fin m)
    (h : ∀ i j, A i (anchor j) = if i = j then 1 else 0) :
    Function.Surjective A.mulVec := by
  intro v
  refine ⟨∑ j, v j • axis (anchor j),?_⟩
  funext i
  rw [mulVec_apply_eq_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [axis,mul_ite,h]

#print axioms Pivot.realize
#print axioms anchor_onto
end
end RectangularH3.Centered
