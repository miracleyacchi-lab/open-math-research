import ElevenChartCalculus
import Mathlib.Analysis.Calculus.FDeriv.Inv

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem strict_finite_product
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (s : Finset J) (f : J → U → ℂ) (x : U)
    (hf : ∀ j ∈ s, ∃ D : U →L[ℂ] ℂ, HasStrictFDerivAt (f j) D x) :
    ∃ D : U →L[ℂ] ℂ, HasStrictFDerivAt (fun y => ∏ j ∈ s, f j y) D x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasStrictFDerivAt_const (x := x) (1 : ℂ)⟩
  | @insert j s hj ih =>
    obtain ⟨A,hA⟩ := hf j (Finset.mem_insert_self _ _)
    obtain ⟨B,hB⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    exact ⟨_, by simpa [Finset.prod_insert hj] using hA.mul hB⟩

theorem strict_finite_sum
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (s : Finset J) (f : J → U → ℂ) (x : U)
    (hf : ∀ j ∈ s, ∃ D : U →L[ℂ] ℂ, HasStrictFDerivAt (f j) D x) :
    ∃ D : U →L[ℂ] ℂ, HasStrictFDerivAt (fun y => ∑ j ∈ s, f j y) D x := by
  classical
  choose D hD using hf
  let E : J → U →L[ℂ] ℂ := fun j => if h : j ∈ s then D j h else 0
  refine ⟨∑ j ∈ s, E j, HasStrictFDerivAt.sum ?_⟩
  intro j hj
  simpa [E, hj] using hD j hj

theorem strict_det_entries
    {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [Fintype J] [DecidableEq J]
    (P : U → Matrix J J ℂ) (x : U)
    (hp : ∀ i j, ∃ D : U →L[ℂ] ℂ,
      HasStrictFDerivAt (fun y => P y i j) D x) :
    ∃ D : U →L[ℂ] ℂ, HasStrictFDerivAt (fun y => (P y).det) D x := by
  classical
  simp only [Matrix.det_apply]
  apply strict_finite_sum
  intro σ _
  obtain ⟨D,hD⟩ := strict_finite_product Finset.univ
    (fun i y => P y (σ i) i) x (fun i _ => hp (σ i) i)
  exact ⟨_, by simpa [smul_eq_mul] using
    (hasStrictFDerivAt_const (x := x) (↑(Equiv.Perm.sign σ) : ℂ)).mul hD⟩

theorem strict_inverse_entry_ratio
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (a d : U → ℂ) (x : U) (hd : d x ≠ 0)
    (A D : U →L[ℂ] ℂ)
    (ha : HasStrictFDerivAt a A x)
    (hD : HasStrictFDerivAt d D x) :
    ∃ E : U →L[ℂ] ℂ, HasStrictFDerivAt (fun y => a y / d y) E x := by
  exact ⟨_, ha.div hD hd⟩

#print axioms strict_det_entries
#print axioms strict_inverse_entry_ratio

end RectangularH3.ElevenCore
