import EvenDivisorPaperBasis1302
import Mathlib.GroupTheory.Perm.Cycle.Basic
namespace RectangularH3.EvenDivisor
open Matrix Equiv
open scoped BigOperators
noncomputable section

/-- The original §6.12 column-weighted cyclic matrix, before choosing the
weights. The diagonal and the one shifted entry are added, which also
represents single-vertex cycles correctly. -/
def cycleColumnMatrix1338 {I R : Type*} [DecidableEq I] [Semiring R]
    (p : Equiv.Perm I) (u : I→R) : Matrix I I R :=
  fun i j => (if i=j then 1 else 0)+(if i=p j then u j else 0)

theorem cycle_perm_only1338 {I : Type*} (p s : Equiv.Perm I)
    (hfix : ∀ i,p i≠i)
    (hcycle : ∀ i j,∃ n : ℕ,(p^n) i=j)
    (h : ∀ i,s i=i ∨ s i=p i) : s=1 ∨ s=p := by
  classical
  by_cases h1:s=1
  · exact Or.inl h1
  · right
    have he : ∃ i,s i≠i := by
      by_contra! hn
      exact h1 (Equiv.ext hn)
    obtain ⟨i,hi⟩:=he
    have hp : s i=p i := (h i).resolve_left hi
    have step (j : I) (hj:s j=p j) : s (p j)=p (p j) := by
      apply (h (p j)).resolve_left
      intro h0
      have hh : s j=s (p j) := hj.trans h0.symm
      exact hfix j (s.injective hh).symm
    have hpw (n : ℕ) : s ((p^n) i)=p ((p^n) i) := by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact step _ ih
    apply Equiv.ext
    intro j
    obtain ⟨n,rfl⟩:=hcycle i j
    exact hpw n

/-- §6.12: on one nontrivial cyclic component exactly the identity
permutation and the whole cycle contribute to the determinant. -/
theorem cycle_det_two_terms1338 {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [Nontrivial I] (p : Equiv.Perm I) (u : I→R)
    (hfix : ∀ i,p i≠i)
    (hcycle : ∀ i j,∃ n : ℕ,(p^n) i=j) :
    (cycleColumnMatrix1338 p u).det=1+Equiv.Perm.sign p • ∏ i,u i := by
  classical
  have hne : (1 : Equiv.Perm I)≠p := by
    intro he
    let i : I := Classical.choice (inferInstance : Nonempty I)
    exact hfix i (by rw [←he];rfl)
  rw [Matrix.det_apply]
  calc
    _ = ∑ s ∈ ({1,p} : Finset (Equiv.Perm I)),Equiv.Perm.sign s •
         ∏ i,cycleColumnMatrix1338 p u (s i) i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have hn : ¬∀ i,s i=i ∨ s i=p i := by
        intro h
        exact hs (by simpa using cycle_perm_only1338 p s hfix hcycle h)
      push Not at hn
      obtain ⟨i,hi,hip⟩:=hn
      have hz : (∏ j,cycleColumnMatrix1338 p u (s j) j)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [cycleColumnMatrix1338,hi,hip]
      rw [hz,smul_zero]
    _ = _ := by
      rw [Finset.sum_pair hne]
      simp [cycleColumnMatrix1338,hfix,Ne.symm]

#print axioms cycle_det_two_terms1338
end
end RectangularH3.EvenDivisor
