import FortyEightProducts
import CutProducts26
import Mathlib.Algebra.MvPolynomial.Funext

/-! Common chart products evaluated as functions coincide with the
    actual product spaces in the mixed-growth formalization. -/
namespace RectangularH3.FortyEight
open Module Set MvPolynomial
variable {E A : Type*} [Field E] [Fintype A] {n : ℕ}

omit [Fintype A] in
theorem product_span_basis27 (C : Fin n → Submodule E (Dual E (A → E)))
    (l : Fin n → ℕ) (g : ∀ i, Fin (l i) → Dual E (A → E))
    (h : ∀ i, C i = Submodule.span E (range (g i))) :
    productSpace C = Submodule.span E (range fun j : ∀ i, Fin (l i) =>
      prodForm (fun i => g i (j i))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    have hv (i : Fin n) : (v i).val ∈ Submodule.span E (range (g i)) := h i ▸ (v i).property
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun E).mp (hv i)
    apply (Submodule.mem_span_range_iff_exists_fun E).mpr
    refine ⟨fun s => ∏ i, c i (s i),?_⟩
    funext x
    rw [Finset.sum_apply]
    change (∑ s : ∀ i, Fin (l i), (∏ i, c i (s i)) * ∏ i, g i (s i) x) =
        ∏ i, (v i).val x
    have he (i : Fin n) : (v i).val x = ∑ j, c i j * g i j x := by
      have eq := congrArg (fun l : Dual E (A → E) => l x) (hc i)
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using eq.symm
    simp_rw [he]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    have hs (i : Fin n) : g i (s i) ∈ C i := by
      rw [h i]
      exact Submodule.subset_span (mem_range_self _)
    exact Submodule.subset_span ⟨fun i => ⟨g i (s i),hs i⟩,rfl⟩

noncomputable def polyToFunction27 : MvPolynomial A E →ₗ[E] ((A → E) → E) :=
  LinearMap.pi fun x => (aeval x).toLinearMap

omit [Fintype A] in
theorem polyToFunction_inj27 [Infinite E] : Function.Injective (polyToFunction27 (E := E) (A := A)) :=
  fun _ _ he => MvPolynomial.funext (congrFun he)

theorem polyToFunction_form27 (f : A → E) (x : A → E) :
    polyToFunction27 (polyForm26 f) x = ∑ a, f a * x a := by
  change eval x (∑ j, C (f j) * X j) = _
  simp

#print axioms product_span_basis27
#print axioms polyToFunction_inj27
end RectangularH3.FortyEight
