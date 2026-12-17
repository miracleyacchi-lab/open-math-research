import CenteredSlots120
import CenteredAnchor121

/-! Transport of the sparse correction in the quotient by the *actual*
successor, including all raw-rank obligations at the same seed. -/
namespace RectangularH3.Centered
open Packet Matrix
noncomputable section
variable {a b c r m n s : ℕ} {L : Motion a r} {g : Fin a} {R : Receiver L b c g}

def ReadyAt (R : Receiver L b c g) (h : Fin R.p) (y : ListOf r b) : Prop :=
  ∀ v : Coords b, ∃ u : (R.packet h).Index → ℂ, ∑ j, u j • y ((R.packet h).row j) = v

structure Correction (R : Receiver L b c g)
    (D : Fin m ↪ Fin r) (U : Fin s ↪ Fin r) (A : Fin n ↪ Fin m) (i : Fin n) where
  h : Fin R.p
  pivot : Pivot A i (b-s) (R.packet h).m
  donor : ∀ j, D (pivot.pick j) = (R.packet h).j j
  scale : pivot.scale = (R.packet h).scale
  up : Fin s → Fin (R.packet h).s
  succ : ∀ j, (R.packet h).u (up j) = U j

namespace Correction
variable {D : Fin m ↪ Fin r} {U : Fin s ↪ Fin r} {A : Fin n ↪ Fin m} {i : Fin n}
variable (H : Correction R D U A i) (y : ListOf r b)
    (F : Matrix (Fin b) (Fin (b-s)) ℂ)

theorem debt_eq (u : Coords (R.packet H.h).m) :
    H.pivot.debt (labels y D * F) u = vecMul (vecMul u (labels y (R.packet H.h).j)) F := by
  rw [vecMul_vecMul,expand_rows]
  change (∑ j, u j • (labels y D * F) (H.pivot.pick j)) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  funext j
  simp only [Matrix.mul_apply,labels,Matrix.of_apply,H.donor]

def addSucc (u : Coords (R.packet H.h).m) (w : Coords s) : (R.packet H.h).Index → ℂ :=
  Sum.elim u (rowMap (fun j => axis (H.up j)) w)

theorem debt_raw (u : Coords (R.packet H.h).m) (w : Coords s) :
    (∑ l, H.addSucc u w l • y ((R.packet H.h).row l)) =
      vecMul u (labels y (R.packet H.h).j) + vecMul w (labels y U) := by
  rw [Fintype.sum_sum_type]
  simp only [Charge.row,addSucc,Sum.elim_inl,Sum.elim_inr]
  rw [← rows_sum,←rows_sum,right_at,rows_sum]
  change _ + (∑ j, w j • y ((R.packet H.h).u (H.up j))) = _
  simp_rw [H.succ]
  rw [rows_sum]

theorem compensation (hf : QuotientSplit (labels y U) F)
    (v : Coords b) (u : Coords (R.packet H.h).m)
    (hu : H.pivot.debt (labels y D * F) u = vecMul v F) :
    ∃ w : Coords s, (∑ l, H.addSucc u w l • y ((R.packet H.h).row l)) = v := by
  rw [H.debt_eq] at hu
  have he : vecMul (v-vecMul u (labels y (R.packet H.h).j)) F = 0 := by
    rw [sub_vecMul,hu,sub_self]
  obtain ⟨w,hw⟩ := (hf.exact _).mp he
  refine ⟨w,?_⟩
  rw [H.debt_raw,hw,add_sub_cancel]

theorem ready (hf : QuotientSplit (labels y U) F) (hz : Spark (labels y D * F)) :
    ReadyAt R H.h y := by
  intro v
  obtain ⟨u,hu,_⟩ := H.pivot.pay _ hz (vecMul v F)
  obtain ⟨w,hw⟩ := H.compensation y F hf v u hu
  exact ⟨H.addSucc u w,hw⟩

theorem actual (hf : QuotientSplit (labels y U) F) (u : Coords (R.packet H.h).m)
    (hu : H.pivot.debt (labels y D * F) u = 0) :
    R.Origin y (vecMul (H.pivot.output u) (labels y D)) (R.packet H.h).i := by
  obtain ⟨w,hw⟩ := H.compensation y F hf 0 u (by rw [zero_vecMul,hu])
  have eq : vecMul (H.pivot.output u) (labels y D) = R.middle y H.h (H.addSucc u w) := by
    rw [H.pivot.output_action, Receiver.middle, Fintype.sum_sum_type]
    simp only [H.scale,addSucc,Charge.factor,Charge.row,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_smul,smul_zero,Finset.sum_const_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    change u j • (R.packet H.h).scale j • y (D (H.pivot.pick j)) = _
    rw [H.donor]
  rw [eq]
  exact .charged _ _ hw

#print axioms ready
#print axioms actual
end Correction
end
end RectangularH3.Centered
