import FourRoute
import CauchyPlus
import ContactColumns

/-! Full rank of each color's square block, via Cauchy interpolation
augmented by the constant row. Each color is tested on an actual nonzero
polynomial open, so their rank tests may share the same group weights. -/
namespace RectangularH3.Four.GroupSizes
open MvPolynomial Packing
noncomputable section

variable {x y b : ℕ} (D : GroupSizes x y b)

def node (j : D.Cols) : ℂ := (((Fintype.equivFin D.Cols j).val + 1 : ℕ) : ℂ)

theorem node_injective : Function.Injective D.node := by
  intro p q h
  exact (Fintype.equivFin D.Cols).injective (Fin.ext (Nat.add_right_cancel
    (Nat.cast_injective h)))

theorem node_ne_zero (j : D.Cols) : D.node j ≠ 0 := by
  intro h
  have hh : ((0 : ℕ) : ℂ) = 0 := Nat.cast_zero
  rw [← hh] at h
  exact Nat.succ_ne_zero _ (Nat.cast_injective h)

def source (z : Fin 4) (i : D.Tests z) : D.Cols :=
  D.selected (D.picks z i).val.1

def localM (z : Fin 4) : Matrix (D.Tests z) (D.Tests z) (MvPolynomial (Fin 4) ℂ) :=
  fun r i => r.elim 1 (fun j =>
    (X z-X (D.source z i).1) * C ((D.node (D.source z i)-D.node ⟨z,j⟩)⁻¹))

def spec (z : Fin 4) (i : Fin 4) : ℂ := if i = z then 1 else 0

theorem local_eval_none (z : Fin 4) (g : Fin 4 → ℂ) (u : D.Tests z → ℂ) :
    ((D.localM z).map (eval g)).mulVec u none = ∑ i, u i := by
  simp [localM, Matrix.mulVec, dotProduct]

theorem local_eval_some (z : Fin 4) (j : Fin (D.dim z)) (u : D.Tests z → ℂ) :
    ((D.localM z).map (eval (spec z))).mulVec u (some j) =
      ∑ i, u i / (D.node (D.source z i)-D.node ⟨z,j⟩) := by
  have hh (i : D.Tests z) : (D.source z i).1 ≠ z := by
    change (D.picks z i).val.1.1 ≠ z
    intro h
    exact target_ne _ _ ((D.picks z i).property.trans h.symm)
  simp [localM,Matrix.mulVec,dotProduct,spec,hh,div_eq_mul_inv,mul_comm]

theorem local_generic (z : Fin 4) :
    Contact.Generic (fun g : Fin 4 → ℂ =>
      Function.Injective ((D.localM z).map (eval g)).mulVec) := by
  apply Contact.generic_injective
  refine ⟨spec z,?_⟩
  intro v w hvw
  have he : ((D.localM z).map (eval (spec z))).mulVec (v-w) = 0 := by
    rw [Matrix.mulVec_sub,hvw,sub_self]
  have h0 : ∑ i, (v-w) i = 0 := by
    rw [← local_eval_none D z (spec z),he]
    rfl
  have htail (j : Fin (D.dim z)) :
      ∑ i, (v-w) i / (D.node (D.source z i)-D.node ⟨z,j⟩) = 0 := by
    rw [← local_eval_some D z j, he]
    rfl
  apply sub_eq_zero.mp
  funext i
  exact cauchyPlus_kernel (fun p => D.node (D.source z p)) (fun j => D.node ⟨z,j⟩)
    (D.node_injective.comp (D.selected.injective.comp (D.slot_mark_injective z)))
    (fun _ _ hh => by cases D.node_injective hh; rfl)
    (fun _ => D.node_ne_zero _) (fun _ => D.node_ne_zero _)
    (fun p j => (fun hh => D.slot_mark_ne_col z p j (D.node_injective hh)))
    (by simp [Tests]) _ h0 htail i

theorem common_local : ∃ g : Fin 4 → ℂ,
    ∀ z, Function.Injective ((D.localM z).map (eval g)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact (Contact.generic_forall (D.local_generic)).nonempty

#print axioms common_local
end
end RectangularH3.Four.GroupSizes
