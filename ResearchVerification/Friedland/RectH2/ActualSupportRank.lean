import ResearchVerification.Friedland.RectH2.PolynomialRightChart
import ResearchVerification.Friedland.RectH2.SupportRankBridge
import ResearchVerification.Friedland.RectH2.GroupedPathKernel

/-! Original 206ad431 §3.2: use a fixed basis of the actual paired
path kernel. Each masked matrix entry is the original diagonal
evaluation of a basis element, with its denominator cleared.
No replacement of the residual kernel or free inverse entries. -/
namespace ResearchVerification.Friedland.RectH2.ActualSupportRank

open Matrix Module WeightedMoments PolynomialRightChart
open scoped BigOperators
variable {G H : Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

noncomputable abbrev Residual (s : G → ℕ) (t : H → ℕ) :=
  LinearMap.ker (GroupedPathKernel.pairedLin s t)

abbrev BasisIndex (s : G → ℕ) (t : H → ℕ) :=
  Fin (finrank ℂ (Residual s t))

noncomputable def residualBasis (s : G → ℕ) (t : H → ℕ) :
    Basis (BasisIndex s t) ℂ (Residual s t) :=
  Module.finBasis ℂ (Residual s t)

/-- The actual column map on the canonical residual space. -/
noncomputable def columnMap (s : G → ℕ) (t : H → ℕ)
    (x : Nodes t → ℂ) (V : Matrix (Nodes t) (Nodes t) ℂ)
    (n : Nodes t) : Residual s t →ₗ[ℂ] (G → ℂ) where
  toFun A g := DiagonalEvaluation.diagonalArray s t x
    (projection t 0 V) A.val g n
  map_add' A B := by
    funext g
    change DiagonalEvaluation.diagonalArray s t x (projection t 0 V)
        (A.val+B.val) g n =
      DiagonalEvaluation.diagonalArray s t x (projection t 0 V) A.val g n +
      DiagonalEvaluation.diagonalArray s t x (projection t 0 V) B.val g n
    simp only [DiagonalEvaluation.diagonalArray,Matrix.add_mul,
      Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c A := by
    funext g
    change DiagonalEvaluation.diagonalArray s t x (projection t 0 V)
        (c • A.val) g n =
      c * DiagonalEvaluation.diagonalArray s t x (projection t 0 V) A.val g n
    simp only [DiagonalEvaluation.diagonalArray,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- A finite polynomial matrix on precisely the original parameter
space, with columns indexed by the original kernel's fixed basis.
Every support uses the same row type and same basis. -/
noncomputable def supportMatrix (s : G → ℕ) (t : H → ℕ)
    (S : Finset (Nodes t)) :
    Matrix (Nodes t × G) (BasisIndex s t) (R t) :=
  fun i j => if i.1 ∈ S then 0 else
    diagonalNumerator s t ((residualBasis s t j).val) i.2 i.1

/-- Entrywise equality, not merely an abstract rank bound, between
the cleared matrix and the genuine outside-support map. -/
theorem eval_supportMatrix (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hn : ∀ n, node t p n ≠ 0)
    (V : Matrix (Nodes t) (Nodes t) ℂ)
    (hV : V * evaluation t 0 (node t p) (weight t p) = 1)
    (S : Finset (Nodes t)) :
    (supportMatrix s t S).map (MvPolynomial.eval p) =
      MvPolynomial.eval p (chartDet t) •
        LinearMap.toMatrix (residualBasis s t)
          (Pi.basisFun ℂ (Nodes t × G))
          (SupportRankBridge.outsideMap (columnMap s t (node t p) V) S) := by
  classical
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]
  have h : MvPolynomial.eval p
      (diagonalNumerator s t ((residualBasis s t j).val) i.2 i.1) =
    MvPolynomial.eval p (chartDet t) *
      DiagonalEvaluation.diagonalArray s t (node t p) (projection t 0 V)
        ((residualBasis s t j).val) i.2 i.1 :=
    congrFun (congrFun (eval_diagonalNumerator s t p hn V hV
      ((residualBasis s t j).val)) i.2) i.1
  by_cases hi : i.1 ∈ S
  · simp [supportMatrix,SupportRankBridge.outsideMap,hi]
  · simp [supportMatrix,SupportRankBridge.outsideMap,columnMap,hi,h]

/-- The rank-nullity identity on the actual residual space. This
discharges the matrix-entry premise of the generic support bridge. -/
theorem actual_support_rank (s : G → ℕ) (t : H → ℕ)
    (p : Param t → ℂ) (hn : ∀ n, node t p n ≠ 0)
    (V : Matrix (Nodes t) (Nodes t) ℂ)
    (hV : V * evaluation t 0 (node t p) (weight t p) = 1)
    (hD : MvPolynomial.eval p (chartDet t)≠0) (S : Finset (Nodes t)) :
    ((supportMatrix s t S).map (MvPolynomial.eval p)).rank +
      finrank ℂ (SupportDimension.supported (columnMap s t (node t p) V) S) =
        finrank ℂ (Residual s t) := by
  exact SupportRankBridge.cleared_support_rank
    (residualBasis s t) (columnMap s t (node t p) V) S
    ((supportMatrix s t S).map (MvPolynomial.eval p))
    (MvPolynomial.eval p (chartDet t)) hD
    (eval_supportMatrix s t p hn V hV S)

/-- Actual simultaneous column injectivity follows from the checked
disjoint-support witness in the original proof. -/
theorem exists_injective_columns (s : G → ℕ) (t : H → ℕ)
    (hcap : ∀ (g : G) (h : H), s g-t h≤3*t h+1) :
    ∃ x : Nodes t → ℂ, (∀ n,x n≠0) ∧ Function.Injective x ∧
      ∃ V : Matrix (Nodes t) (Nodes t) ℂ,
        V * LagrangeRightChart.chart t x=1 ∧
        ∀ A : Residual s t, (∀ n, columnMap s t x V n A=0) → A=0 := by
  obtain ⟨x,hn,hi,V,hV,hdet⟩ := LagrangeRightChart.exists_actual_right_detector s t hcap
  refine ⟨x,hn,hi,V,hV,?_⟩
  intro A hA
  apply Subtype.ext
  apply hdet A.val (LinearMap.mem_ker.mp A.property)
  ext g n
  exact congrFun (hA n) g

#print axioms eval_supportMatrix
#print axioms actual_support_rank
#print axioms exists_injective_columns
end ResearchVerification.Friedland.RectH2.ActualSupportRank
