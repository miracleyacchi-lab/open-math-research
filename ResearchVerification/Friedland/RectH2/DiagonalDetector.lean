import ResearchVerification.Friedland.RectH2.DiagonalEvaluation
import ResearchVerification.Friedland.RectH2.LeftStackedRank
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Original RECT-H2 paper 206ad431 §3.2, the Lagrange detector.
Clear the denominators before the original specialization in which
the chosen node is 1 and all other nodes tend to 0. This gives
a polynomial proof of nonvanishing, without an independence
assumption on the inverse-matrix coefficients. -/
namespace ResearchVerification.Friedland.RectH2.DiagonalDetector

open scoped BigOperators
open MvPolynomial

abbrev Node (t : ℕ) := Fin (3*t+1)

/-- The numerator of the chosen node's Lagrange basis polynomial,
with the actual node coordinates as variables. -/
noncomputable def symbolicNodal (t : ℕ) (i : Node t) :
    Polynomial (MvPolynomial (Node t) ℂ) :=
  Lagrange.nodal (Finset.univ.erase i) (fun j => X j)

noncomputable def numerator (t : ℕ) (i : Node t) :
    MvPolynomial (Node t) ℂ :=
  ∑ j : Fin (t+1), (-1)^j.val * X i^(3*(t-j.val)) *
    (symbolicNodal t i).coeff (3*j.val)

noncomputable def numericNumerator (t : ℕ) (x : Node t → ℂ)
    (i : Node t) : ℂ :=
  ∑ j : Fin (t+1), (-1:ℂ)^j.val * (x i)^(3*(t-j.val)) *
    (Lagrange.nodal (Finset.univ.erase i) x).coeff (3*j.val)

theorem map_symbolicNodal (t : ℕ) (i : Node t) (x : Node t → ℂ) :
    (symbolicNodal t i).map (eval x) =
      Lagrange.nodal (Finset.univ.erase i) x := by
  classical
  unfold symbolicNodal Lagrange.nodal
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

theorem evaluate_numerator (t : ℕ) (i : Node t) (x : Node t → ℂ) :
    eval x (numerator t i) = numericNumerator t x i := by
  unfold numerator numericNumerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_mul,map_pow,map_neg,map_one,map_pow,eval_X,
    ← Polynomial.coeff_map,map_symbolicNodal]

/-- The exact algebraic version of the original pole limit. -/
def spike (t : ℕ) (i : Node t) (j : Node t) : ℂ :=
  if j=i then 1 else 0

theorem spike_nodal (t : ℕ) (i : Node t) :
    Lagrange.nodal (Finset.univ.erase i) (spike t i) =
      (Polynomial.X : Polynomial ℂ)^(3*t) := by
  classical
  unfold Lagrange.nodal
  calc
    _ = ∏ j ∈ Finset.univ.erase i, (Polynomial.X : Polynomial ℂ) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1
      simp [spike,hne]
    _ = _ := by simp

theorem spike_numerator (t : ℕ) (i : Node t) :
    numericNumerator t (spike t i) i=(-1:ℂ)^t := by
  classical
  unfold numericNumerator
  rw [spike_nodal]
  simp only [spike,if_pos rfl,one_pow,mul_one,Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (Fin.last t)]
  · simp
  · intro j _ hj
    have hne : 3*j.val≠3*t := by
      intro h
      apply hj
      apply Fin.ext
      change j.val=t
      omega
    rw [if_neg hne,mul_zero]
  · simp

theorem numerator_nonzero (t : ℕ) (i : Node t) :
    numerator t i ≠ 0 := by
  intro hz
  have H := congrArg (eval (spike t i)) hz
  rw [evaluate_numerator,spike_numerator,map_zero] at H
  exact (pow_ne_zero _ (by norm_num : (-1:ℂ)≠0)) H

/-- Use the true Lagrange coefficient of exponent 3j, multiplied by
the node as required by the original Laurent evaluation matrix. -/
noncomputable def lagrangeRows (t : ℕ) (x : Node t → ℂ) (i : Node t) :
    Fin (t+1) → ℂ :=
  fun j => x i * (Lagrange.basis Finset.univ x i).coeff (3*j.val)

theorem lagrange_detector (t : ℕ) (x : Node t → ℂ) (i : Node t) :
    DiagonalEvaluation.detector t (x i) (lagrangeRows t x i) =
      x i * Lagrange.nodalWeight Finset.univ x i * numericNumerator t x i := by
  classical
  have hb : Lagrange.basis Finset.univ x i =
      Polynomial.C (Lagrange.nodalWeight Finset.univ x i) *
        Lagrange.nodal (Finset.univ.erase i) x := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
      ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)]
  unfold DiagonalEvaluation.detector lagrangeRows numericNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hb,Polynomial.coeff_C_mul]
  ring

/-- All detectors, nonzero nodes and distinct cubes are simultaneous.
The product is taken in the polynomial ring before specialization. -/
noncomputable def goodNodes (t : ℕ) : MvPolynomial (Node t) ℂ :=
  ∏ i : Node t, numerator t i * X i *
    (∏ j ∈ Finset.univ.erase i, (X i^3-X j^3))

theorem goodNodes_nonzero (t : ℕ) : goodNodes t≠0 := by
  classical
  unfold goodNodes
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply mul_ne_zero (mul_ne_zero (numerator_nonzero t i) ?_) ?_
  · intro hz
    have H := congrArg (eval (spike t i)) hz
    simp [spike] at H
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    intro hz
    have H := congrArg (eval (spike t i)) hz
    simp [spike,hn] at H

theorem exists_good_nodes (t : ℕ) :
    ∃ x : Node t → ℂ, (∀ i,x i≠0) ∧
      Function.Injective (fun i => (x i)^3) ∧
      ∀ i, DiagonalEvaluation.detector t (x i) (lagrangeRows t x i)≠0 := by
  classical
  have hex : ∃ x : Node t → ℂ, eval x (goodNodes t)≠0 := by
    by_contra! h
    apply goodNodes_nonzero t
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  have all (i : Node t) :
      eval x (numerator t i) * x i *
        (∏ j ∈ Finset.univ.erase i, ((x i)^3-(x j)^3))≠0 := by
    unfold goodNodes at hx
    simp only [map_prod,map_mul,map_pow,map_sub,eval_X] at hx
    exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)
  have hn (i : Node t) : x i≠0 := by
    intro hz
    exact all i (by rw [hz,mul_zero,zero_mul])
  have hcube : Function.Injective (fun i => (x i)^3) := by
    intro i j hij
    by_contra hne
    have hm : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ j⟩
    have hp : (∏ k ∈ Finset.univ.erase i, ((x i)^3-(x k)^3))≠0 :=
      fun hz => all i (by rw [hz,mul_zero])
    exact (Finset.prod_ne_zero_iff.mp hp) j hm (sub_eq_zero.mpr hij)
  have hxi : Function.Injective x := by
    intro i j hij
    exact hcube (congrArg (fun z : ℂ => z^3) hij)
  refine ⟨x,hn,hcube,?_⟩
  intro i
  rw [lagrange_detector]
  have hnum : numericNumerator t x i≠0 := by
    intro hz
    apply all i
    rw [evaluate_numerator,hz,zero_mul,zero_mul]
  exact mul_ne_zero (mul_ne_zero (hn i)
    (Lagrange.nodalWeight_ne_zero hxi.injOn (Finset.mem_univ i))) hnum

#print axioms map_symbolicNodal
#print axioms evaluate_numerator
#print axioms spike_nodal
#print axioms spike_numerator
#print axioms numerator_nonzero
#print axioms lagrange_detector
#print axioms goodNodes_nonzero
#print axioms exists_good_nodes
end ResearchVerification.Friedland.RectH2.DiagonalDetector
