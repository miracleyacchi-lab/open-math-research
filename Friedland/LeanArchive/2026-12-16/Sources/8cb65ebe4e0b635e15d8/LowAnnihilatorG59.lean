import HardRowsG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Explicit basis columns for a prescribed recipient annihilator.
They are the identity outside one selected pivot row. -/
def hyperMatrix [DecidableEq I] (f : I → ℂ) (k : I) (E : J ≃ {i : I // i ≠ k}) :
    Matrix I J ℂ :=
  fun i j => if i=k then -f (E j).val / f k else if i=(E j).val then 1 else 0

omit [Fintype I] in
theorem hyperMatrix_inj [DecidableEq I] (f : I → ℂ) (k : I)
    (E : J ≃ {i : I // i ≠ k}) :
    Function.Injective (hyperMatrix f k E).mulVec := by
  classical
  intro u v h
  funext j
  have hs (j' : J) : (E j).val = (E j').val ↔ j'=j := by
    constructor
    · intro hh
      exact E.injective (Subtype.ext hh.symm)
    · intro hh
      rw [hh]
  have hu (q : J → ℂ) : (hyperMatrix f k E).mulVec q (E j).val = q j := by
    simp [Matrix.mulVec,dotProduct,hyperMatrix,(E j).property,hs,ite_mul]
  rw [← hu u,← hu v,h]

omit [Fintype J] in
theorem hyperMatrix_ann [DecidableEq I] (f : I → ℂ) (k : I) (hk : f k ≠ 0)
    (E : J ≃ {i : I // i ≠ k}) (j : J) : ∑ i, f i * hyperMatrix f k E i j = 0 := by
  classical
  have hne := (E j).property
  have hsum (i : I) : f i * hyperMatrix f k E i j =
      (if i=k then f k * (-f (E j).val / f k) else 0) +
      (if i=(E j).val then f (E j).val else 0) := by
    by_cases hi : i=k
    · subst i; simp [hyperMatrix,Ne.symm hne]
    · by_cases hh : i=(E j).val
      · subst i; simp [hyperMatrix,hne]
      · simp [hyperMatrix,hi,hh]
  simp_rw [hsum]
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq',mul_div_cancel₀ _ hk]
  simp

/-- Given any nonzero low-row quotient covector, choose actual tilts
so that this covector annihilates the full-column-rank low matrix. -/
theorem low_covector_specialization {a b c : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] (y : U → Vec b) (z : V → Vec c)
    (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z) (i k : Fin a)
    (f : Fin (b-Fintype.card U) ⊕ Fin (c-Fintype.card V) → ℂ) (j₀) (hf : f j₀ ≠ 0)
    (E : Diff i k ≃ {j // j ≠ j₀}) :
    ∃ p : TiltPar a b c → ℂ,
      let M := (hardMatrix y z hy hz i k).map (eval p)
      Function.Injective M.mulVec ∧ ∀ j, ∑ l, f l * M l j = 0 := by
  classical
  obtain ⟨p,hp⟩ := hardMatrix_any y z hy hz i k (hyperMatrix f j₀ E)
  refine ⟨p,?_⟩
  dsimp only
  rw [hp]
  exact ⟨hyperMatrix_inj f j₀ E,hyperMatrix_ann f j₀ hf E⟩
#print axioms low_covector_specialization
end
end RectangularH3.G59
