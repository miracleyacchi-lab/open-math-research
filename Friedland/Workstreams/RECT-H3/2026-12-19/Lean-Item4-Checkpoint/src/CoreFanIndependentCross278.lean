import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod

/-! The small-contact incidence charges all selected cross domains
provided their second projections are injective outside the selected
second marks. This is proved on the actual physical row/column cross. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped BigOperators
noncomputable section
variable {K I U V : Type*} [Field K] [Fintype I] [DecidableEq U] [DecidableEq V]

theorem core_cross_sum_injective278 (first : I ↪ U) (second : I ↪ V)
    (a : I → U → K) (b : I → V → K)
    (pr : ∀ i, (∀ v, v ∉ Set.range second → b i v = 0) → b i = 0)
    (zero : ∀ u v, (∑ i : I, ((if first i=u then b i v else 0) +
      (if second i=v then a i u else 0))) = 0) :
    a = 0 ∧ b = 0 := by
  classical
  have hB (i : I) : b i = 0 := by
    apply pr i
    intro v hv
    have hz := zero (first i) v
    have hh (j : I) : second j ≠ v := fun h => hv ⟨j,h⟩
    simp only [hh,if_false,add_zero] at hz
    rw [Finset.sum_eq_single i] at hz
    · simpa using hz
    · intro j _ hj
      exact if_neg (fun he => hj (first.injective he))
    · simp
  refine ⟨?_,funext hB⟩
  funext i u
  have hz : (∑ j, if second j=second i then a j u else 0)=0 := calc
    _ = (∑ j, ((if first j=u then b j (second i) else 0) +
        (if second j=second i then a j u else 0))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hB j]
      simp
    _ = 0 := zero u (second i)
  rw [Finset.sum_eq_single i] at hz
  · simpa using hz
  · intro j _ hj
    exact if_neg (fun he => hj (second.injective he))
  · simp

variable {D W : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module K W]
variable {m u g : ℕ}

def coreSmallEval278 (v : Fin m × Fin u → D) (Q : Fin m → W →ₗ[K] (Fin g → K)) :
    (D →ₗ[K] W) →ₗ[K] (Fin m × Fin u → Fin g → K) where
  toFun F i := Q i.1 (F (v i))
  map_add' := by intro f t; funext i; simp
  map_smul' := by intro c f; funext i; simp

theorem core_small_eval_onto278 (v : Fin m × Fin u → D) (hv : LinearIndependent K v)
    (Q : Fin m → W →ₗ[K] (Fin g → K)) (hQ : ∀ i, Function.Surjective (Q i)) :
    Function.Surjective (coreSmallEval278 v Q) := by
  classical
  intro y
  choose x hx using fun i : Fin m × Fin u => hQ i.1 (y i)
  let b := Basis.span hv
  let f := b.constr K x
  obtain ⟨F,hF⟩ := f.exists_extend
  refine ⟨F,?_⟩
  funext i
  have h := (LinearMap.congr_fun hF (b i)).trans (b.constr_basis K x i)
  have hi : F (v i) = x i := by
    simpa only [b,Basis.span_apply,LinearMap.comp_apply,Submodule.subtype_apply] using h
  exact (congrArg (Q i.1) hi).trans (hx i)

#print axioms core_cross_sum_injective278
#print axioms core_small_eval_onto278
end
end RectangularH3.FortyEight.SmallWide
