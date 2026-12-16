import KernelOrbit28
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! An infinitesimal form of the maximal-rank principle for arbitrary
    rectangular polynomial matrices. No smoothness axiom is used. -/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial
noncomputable section
variable {σ I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem kernel_identity28 (M : Matrix I J (MvPolynomial σ ℂ)) (u : J → MvPolynomial σ ℂ)
    (hg : Contact.Generic (fun x => (M.map (eval x)).mulVec (eval x ∘ u) = 0)) :
    M.mulVec u = 0 := by
  funext i
  change ∑ j, M i j * u j = 0
  by_contra he
  have hn : Contact.Generic (fun x : σ → ℂ => eval x (∑ j, M i j * u j) ≠ 0) :=
    ⟨_,he,fun _ h => h⟩
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,hx,hx'⟩ := (hg.and hn).nonempty
  apply hx'
  simp only [map_sum,map_mul]
  exact congrFun hx i

theorem jet_range28 (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ)
    (hm : ∀ x : σ → ℂ, Gale.rankC (M.map (eval x)) ≤ Gale.rankC (M.map (eval z)))
    (d : σ) (v : J → ℂ) (hv : (M.map (eval z)).mulVec v = 0) :
    ((M.map (pderiv d)).map (eval z)).mulVec v ∈
      LinearMap.range (M.map (eval z)).mulVecLin := by
  obtain ⟨u,hu,hg⟩ := section_at_max28 M z hm v hv
  have hh := kernel_identity28 M u hg
  refine ⟨-(eval z ∘ (pderiv d) ∘ u),?_⟩
  rw [map_neg,← hu]
  funext i
  have he : ∑ j, M i j * u j = 0 := congrFun hh i
  have he' := congrArg (eval z) (congrArg (pderiv d) he)
  simp only [map_sum,pderiv_mul,map_add,map_mul,map_zero,Finset.sum_add_distrib] at he'
  exact neg_eq_of_add_eq_zero_left he'

#print axioms kernel_identity28
#print axioms jet_range28
end
end RectangularH3.FortyEight
