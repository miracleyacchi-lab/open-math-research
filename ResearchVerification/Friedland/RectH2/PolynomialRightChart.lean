import ResearchVerification.Friedland.RectH2.LagrangeRightChart
import ResearchVerification.Friedland.RectH2.GenericRankOpen

/-! Original 206ad431 §3.2, 2c864453 §5: clear the actual inverse
chart denominators before taking simultaneous generic rank opens.
All polynomial entries use the same original node and weight variables.
The support-rank permutation and final repair are separate obligations. -/
namespace ResearchVerification.Friedland.RectH2.PolynomialRightChart

open Matrix WeightedMoments MvPolynomial
open scoped BigOperators
variable {G H : Type} [Fintype H] [DecidableEq H]

abbrev Nodes (t : H → ℕ) := Index t 0
abbrev Param (t : H → ℕ) := Nodes t ⊕ (Nodes t × H)
abbrev R (t : H → ℕ) := MvPolynomial (Param t) ℂ

def node (t : H → ℕ) (p : Param t → ℂ) (n : Nodes t) : ℂ :=
  p (.inl n)

def weight (t : H → ℕ) (p : Param t → ℂ) (n : Nodes t) (h : H) : ℂ :=
  p (.inr (n,h))

/-- The true evaluation matrix multiplied on the left by the
diagonal of nodes, so all exponents are nonnegative. -/
noncomputable def polyChart (t : H → ℕ) : Matrix (Nodes t) (Nodes t) (R t) :=
  fun n j => MvPolynomial.X (.inr (n,j.1)) * MvPolynomial.X (.inl n)^j.2.val

noncomputable def chartDet (t : H → ℕ) : R t :=
  (polyChart t).det

-- Keep reduction of the scalar identity independent of the large
-- dependent matrix indices and multivariate polynomial instances.
private theorem scale_entry (a x : ℂ) (e : ℕ) (hx : x≠0) :
    a*x^e = x*(a*x⁻¹*x^e) := by
  calc
    _ = (x*x⁻¹)*(a*x^e) := by rw [mul_inv_cancel₀ hx,one_mul]
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem eval_polyChart (t : H → ℕ) (p : Param t → ℂ)
    (hn : ∀ n, node t p n ≠ 0) :
    (polyChart t).map (eval p) =
      diagonal (node t p) * evaluation t 0 (node t p) (weight t p) := by
  classical
  apply Matrix.ext
  intro n j
  rw [Matrix.map_apply,Matrix.diagonal_mul]
  simp only [polyChart,map_mul,map_pow,eval_X,evaluation]
  exact scale_entry (weight t p n j.1) (node t p n) j.2.val (hn n)

theorem eval_chartDet (t : H → ℕ) (p : Param t → ℂ) :
    eval p (chartDet t) = ((polyChart t).map (eval p)).det := by
  unfold chartDet
  rw [RingHom.map_det,RingHom.mapMatrix_apply]

/-- The determinant polynomial is not identically zero: use the
already constructed actual disjoint-support Lagrange chart. -/
theorem chartDet_nonzero (t : H → ℕ) : chartDet t ≠ 0 := by
  classical
  obtain ⟨x,hn,hcube,_⟩ := LagrangeRightChart.exists_global_nodes t
  have hx : Function.Injective x := by
    intro a b hab
    exact hcube (congrArg (fun z : ℂ => z^3) hab)
  let α := EvaluationChart.supportWeights t 0 (Equiv.refl (Nodes t))
  let p : Param t → ℂ := Sum.elim x (fun a => α a.1 a.2)
  obtain ⟨V,hV⟩ := EvaluationChart.support_left_inverse t 0
    (Equiv.refl (Nodes t)) x hx hn
  have hd : (evaluation t 0 x α).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse hV
  have hdiag : (diagonal x).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => hn n)
  intro hz
  have H := congrArg (eval p) hz
  rw [map_zero,eval_chartDet,eval_polyChart t p hn,Matrix.det_mul] at H
  change (diagonal x).det * (evaluation t 0 x α).det = 0 at H
  exact (mul_ne_zero hdiag hd) H

/-- Polynomial numerator of the actual weighted inverse. If W is
the row-scaled evaluation chart, then adj(W) diag(x) = det(W) E⁻¹.
Unlike an independently specified projected matrix, this expression
retains every original dependence between its entries. -/
noncomputable def inverseNumerator (t : H → ℕ) :
    Matrix (Nodes t) (Nodes t) (R t) :=
  (polyChart t).adjugate * diagonal (fun n => MvPolynomial.X (.inl n))

theorem eval_inverseNumerator (t : H → ℕ) (p : Param t → ℂ)
    (hn : ∀ n, node t p n ≠ 0)
    (V : Matrix (Nodes t) (Nodes t) ℂ)
    (hV : V * evaluation t 0 (node t p) (weight t p) = 1) :
    (inverseNumerator t).map (eval p) = eval p (chartDet t) • V := by
  classical
  let E := evaluation t 0 (node t p) (weight t p)
  let W := (polyChart t).map (eval p)
  have hW : W = diagonal (node t p) * E := eval_polyChart t p hn
  have hadj : (polyChart t).adjugate.map (eval p) = W.adjugate :=
    (eval p).map_adjugate (polyChart t)
  have hdiag :
      (diagonal (fun n : Nodes t => (MvPolynomial.X (.inl n) : R t))).map (eval p) =
        diagonal (node t p) := by
    ext i j
    by_cases h : i=j <;> simp [h,node]
  have hEV : E * V = 1 := mul_eq_one_comm.mp hV
  have hD : eval p (chartDet t) = W.det := eval_chartDet t p
  unfold inverseNumerator
  rw [Matrix.map_mul,hadj,hdiag,hD]
  calc
    W.adjugate * diagonal (node t p) =
        (W.adjugate * diagonal (node t p)) * (E * V) := by rw [hEV,Matrix.mul_one]
    _ = (W.adjugate * W) * V := by rw [hW]; simp only [Matrix.mul_assoc]
    _ = W.det • V := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

/-- The actual diagonal column evaluation on a fixed residual array,
with its common denominator cleared. -/
noncomputable def diagonalNumerator (s : G → ℕ) (t : H → ℕ)
    (A : Matrix (Input s) (Output t) ℂ) : Matrix G (Nodes t) (R t) :=
  fun g n => ∑ a : Fin (s g), MvPolynomial.X (.inl n)^(3*a.val) *
    (∑ j : Output t, C (A ⟨g,a⟩ j) *
      inverseNumerator t (rowIndex t 0 j) n)

-- Abstract the scalar finite-sum calculation away from the actual
-- dependent column types, so elaboration does not unfold adjugates.
private theorem scalar_sum_clear {A B : Type} [Fintype A] [Fintype B]
    (d : ℂ) (f : A → ℂ) (g : A → B → ℂ) (v : B → ℂ) :
    (∑ i : A, f i * (∑ j : B, g i j * (d*v j))) =
      d * (∑ i : A, f i * (∑ j : B, g i j*v j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 1000000 in
theorem eval_diagonalNumerator (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hn : ∀ n, node t p n ≠ 0)
    (V : Matrix (Nodes t) (Nodes t) ℂ)
    (hV : V * evaluation t 0 (node t p) (weight t p) = 1)
    (A : Matrix (Input s) (Output t) ℂ) :
    (diagonalNumerator s t A).map (eval p) =
      eval p (chartDet t) •
        DiagonalEvaluation.diagonalArray s t (node t p) (projection t 0 V) A := by
  apply Matrix.ext
  intro g n
  have hi := eval_inverseNumerator t p hn V hV
  have hentry (j : Output t) :
      eval p (inverseNumerator t (rowIndex t 0 j) n) =
        eval p (chartDet t) * V (rowIndex t 0 j) n := by
    exact congrArg (fun M : Matrix (Nodes t) (Nodes t) ℂ => M (rowIndex t 0 j) n) hi
  simp only [Matrix.map_apply,diagonalNumerator,map_sum,map_mul,map_pow,
    eval_X,eval_C,hentry,Matrix.smul_apply,smul_eq_mul,
    DiagonalEvaluation.diagonalArray,Matrix.mul_apply,projection,Matrix.submatrix_apply,id_eq]
  exact scalar_sum_clear (eval p (chartDet t)) (fun a : Fin (s g) => (node t p n)^(3*a.val))
    (fun a j => A ⟨g,a⟩ j) (fun j : Output t => V (rowIndex t 0 j) n)

#print axioms eval_polyChart
#print axioms eval_chartDet
#print axioms chartDet_nonzero
#print axioms eval_inverseNumerator
#print axioms eval_diagonalNumerator
end ResearchVerification.Friedland.RectH2.PolynomialRightChart
