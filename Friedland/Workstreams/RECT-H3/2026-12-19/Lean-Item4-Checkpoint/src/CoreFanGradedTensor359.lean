import CoreFanContactTensor286
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A graded coefficient quotient contributes its entire prefix-contact
tensor and independently the outside coefficient directions over each
coordinate of the remaining contact space. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct BigOperators

theorem fan_grade_tensor_lower359
    {K V S I : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (D : Submodule K S) (M : Submodule K (V ⊗[K] S))
    (b : Module.Basis I K (S ⧸ D)) (rep : I → S)
    (hrep : ∀ i, D.mkQ (rep i)=b i)
    (U : I → Submodule K V) (d : ℕ)
    (hU : ∀ i, d≤finrank K (U i))
    (hprefix : ∀ (x : V) (y : D), x ⊗ₜ[K] (y : S) ∈ M)
    (houtside : ∀ (i : I) (x : U i), (x : V) ⊗ₜ[K] rep i ∈ M) :
    finrank K V*finrank K D+d*finrank K (S ⧸ D) ≤ finrank K M := by
  classical
  let q : V ⊗[K] S →ₗ[K] V ⊗[K] (S ⧸ D) :=
    TensorProduct.map LinearMap.id D.mkQ
  let qM := q.domRestrict M
  let s : V ⊗[K] D →ₗ[K] V ⊗[K] S :=
    TensorProduct.map LinearMap.id D.subtype
  obtain ⟨v,hv⟩ := D.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr D.injective_subtype)
  let t : V ⊗[K] S →ₗ[K] V ⊗[K] D := TensorProduct.map LinearMap.id v
  have ht : t.comp s = LinearMap.id := by
    dsimp [t,s]
    rw [← TensorProduct.map_comp, LinearMap.id_comp, hv, TensorProduct.map_id]
  have hs (x : V ⊗[K] D) : s x ∈ M ∧ q (s x)=0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have hy : D.mkQ (y:S)=0 := by simp
      simpa [s,q,hy] using hprefix x y
    | add x y hx hy =>
      rw [map_add,map_add,hx.2,hy.2,add_zero]
      simp only [and_true]
      exact M.add_mem hx.1 hy.1
  let j : V ⊗[K] D →ₗ[K] M := s.codRestrict M (fun x => (hs x).1)
  let jK : V ⊗[K] D →ₗ[K] ker qM := j.codRestrict _ (fun x => (hs x).2)
  have hj : Function.Injective jK := by
    intro x y h
    have he := congrArg (fun a : ker qM => t (a.val.val)) h
    change (t.comp s) x = (t.comp s) y at he
    simpa only [ht,LinearMap.id_apply] using he
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have hTD : finrank K (V ⊗[K] D)=finrank K V*finrank K D := by
    rw [Module.finrank_eq_card_basis ((Module.finBasis K V).tensorProduct (Module.finBasis K D))]
    simp
  rw [hTD] at hk

  let out : (∀ i, U i) →ₗ[K] V ⊗[K] S :=
    ∑ i, ((TensorProduct.mk K V S).flip (rep i)).comp
      ((U i).subtype.comp (LinearMap.proj i))
  have hout (x : ∀ i, U i) : out x = ∑ i, (x i : V) ⊗ₜ[K] rep i := by
    simp [out, LinearMap.flip_apply]
  let outM := out.codRestrict M (by intro x; rw [hout]; exact M.sum_mem fun i _ => houtside i (x i))
  let outQ := qM.comp outM
  have houtQ (x : ∀ i, U i) : outQ x = ∑ i, (x i : V) ⊗ₜ[K] b i := by
    change q (out x)=_
    rw [hout,map_sum]
    simp [q,hrep]
  have hOutInj : Function.Injective outQ := by
    intro x y h
    funext i
    apply Subtype.ext
    let get : V ⊗[K] (S ⧸ D) →ₗ[K] V :=
      (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id (b.coord i))
    have hcoord (v : ∀ j, U j) : get (outQ v) = (v i : V) := by
      rw [houtQ, map_sum]
      simp [get, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm,
        ite_smul]
    exact (hcoord x).symm.trans ((congrArg get h).trans (hcoord y))
  let outR : (∀ i, U i) →ₗ[K] range qM := outQ.codRestrict _ (fun x => ⟨outM x,rfl⟩)
  have hr := LinearMap.finrank_le_finrank_of_injective (f:=outR)
    (fun x y h => hOutInj (congrArg Subtype.val h))
  rw [Module.finrank_pi_fintype] at hr
  have hr' : d*finrank K (S ⧸ D)≤finrank K (range qM) := by
    apply le_trans _ hr
    rw [Module.finrank_eq_card_basis b, Nat.mul_comm]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hU i) :
        (∑ _ : I, d) ≤ ∑ i, finrank K (U i))
  have hd := qM.finrank_range_add_finrank_ker
  omega

#print axioms fan_grade_tensor_lower359
end RectangularH3.FortyEight.SmallWide
