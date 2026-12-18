import SeamMarkedLift152
import Mathlib.Tactic.FieldSimp

/-! Genuinely normalized linear-velocity rows in a deficient-core quotient.
At velocity v=s, each divided difference is exactly 1. Restoring the
ordinary arm gives the SAME middle marked image W at each primary label.
The derivative rows are literal as in REP §1 / MIX (6), no rank oracle. -/
namespace RectangularH3.SmallWide.Deficient152
open LinearMap Submodule Module
open scoped BigOperators TensorProduct
noncomputable section

def coreLinearCombination {F I V : Type*} [Field F] [Fintype I]
    [AddCommGroup V] [Module F V] (y : I → V) : (I→F) →ₗ[F] V :=
  { toFun := fun w => ∑ i, w i • y i
    map_add' := fun w v => by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := fun r w => by simp [Finset.smul_sum,smul_smul] }

/-- On a thin quotient use the actual divided differences at the fixed
velocity v=s, plus their marked ordinary rows. The quotient receives
all of W at every actual basis third mark. -/
theorem span_from_literal_primary_velocity
    {F I J V T : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup V] [Module F V] [AddCommGroup T] [Module F T]
    (B : Submodule F V) (H : Submodule F (V ⊗[F] T))
    (W : Submodule F (I→F)) (y : I→V) (s : I→F) (hs : Function.Injective s)
    (j : J ↪ I) (z : Basis J F T)
    (onto : Function.Surjective (B.mkQ.comp ((coreLinearCombination y).comp W.subtype)))
    (ordinary : ∀ u, y (j u) ⊗ₜ[F] z u ∈ H)
    (movement : ∀ u (w : W),
      (∑ i ∈ Finset.univ.erase (j u),
        (((s i-s (j u))/(s i-s (j u))) * w.val i) • y i) ⊗ₜ[F] z u ∈ H) :
    H ⊔ range (B.subtype.rTensor T)=⊤ := by
  classical
  let A := range ((coreLinearCombination y).comp W.subtype)
  have hA : A.map B.mkQ = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨w,hw⟩ := onto x
    exact ⟨((coreLinearCombination y).comp W.subtype) w,⟨w,rfl⟩,hw⟩
  apply tensor_span_of_marked_primary_basis B H z (fun _ => A) (fun _ => hA)
  intro u v hv
  obtain ⟨w,hw⟩ := hv
  have heq : (∑ i ∈ Finset.univ.erase (j u),
        (((s i-s (j u))/(s i-s (j u))) * w.val i) • y i) =
      ∑ i ∈ Finset.univ.erase (j u), w.val i • y i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn := (Finset.mem_erase.mp hi).1
    rw [div_self (sub_ne_zero.mpr (fun h => hn (hs h))),one_mul]
  have hm := movement u w
  rw [heq] at hm
  have ho : (w.val (j u) • y (j u)) ⊗ₜ[F] z u ∈ H := by
    rw [← TensorProduct.smul_tmul']
    exact H.smul_mem (w.val (j u)) (ordinary u)
  have ht := H.add_mem hm ho
  rw [← TensorProduct.add_tmul,Finset.sum_erase_add _ _ (Finset.mem_univ _)] at ht
  rw [← hw]
  exact ht

#print axioms span_from_literal_primary_velocity
end
end RectangularH3.SmallWide.Deficient152
