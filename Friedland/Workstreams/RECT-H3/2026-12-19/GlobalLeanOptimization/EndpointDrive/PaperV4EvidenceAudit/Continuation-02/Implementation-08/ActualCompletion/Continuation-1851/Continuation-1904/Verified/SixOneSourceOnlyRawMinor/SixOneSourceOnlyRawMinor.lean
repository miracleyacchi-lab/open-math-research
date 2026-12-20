import SixOneRawEvenWeights
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {G B L P N K T : Type*} [Fintype B] [DecidableEq B]

abbrev SourceOnlyVar (G B L T : Type*) := (G × B × B) ⊕ (L × T)

def sourceOnlyMiddleNumerator (s g : G) (rk : K → B) (pos : L → B) (k : K) (l : L) :
    MvPolynomial (SourceOnlyVar G B L T) ℂ :=
  rename Sum.inl ((((rawOwnerFrame g).adjugate * rawOwnerFrame s) : Matrix B B (MvPolynomial (G × B × B) ℂ)) (rk k) (pos l))

def sourceOnlyMinorMatrix [Fintype N] (s g : G) (rk : K → B) (pos : L → B)
    (ev : P → L) (nb : P → N → L)
    (rate : P → N → ℂ) (w : P → N → MvPolynomial (G × B × B) ℂ) :
    Matrix (K × T) (L ⊕ P) (MvPolynomial (SourceOnlyVar G B L T) ℂ) :=
  Matrix.fromCols
    (Matrix.of fun p l => sourceOnlyMiddleNumerator s g rk pos p.1 l * X (Sum.inr (l,p.2)))
    (Matrix.of fun p d => (∑ j, sourceOnlyMiddleNumerator s g rk pos p.1 (nb d j) *
      C (rate d j) * rename Sum.inl (w d j)) * X (Sum.inr (ev d,p.2)))

def sourceOnlyPhysicalMatrix [Fintype N] (Y : K → L → ℂ) (Z : L → T → ℂ)
    (ev : P → L) (nb : P → N → L) (rate U : P → N → ℂ) :
    Matrix (K × T) (L ⊕ P) ℂ :=
  Matrix.fromCols
    (Matrix.of fun p l => Y p.1 l * Z l p.2)
    (Matrix.of fun p d => (∑ j, Y p.1 (nb d j) * rate d j * U d j) * Z (ev d) p.2)

theorem sourceOnlyMinorMatrix_readback [Fintype N]
    (s g : G) (rk : K → B) (pos : L → B) (x : G × B × B → ℂ)
    (Z : L → T → ℂ) (ev : P → L) (nb : P → N → L) (rate : P → N → ℂ)
    (w : P → N → MvPolynomial (G × B × B) ℂ) (U : P → N → ℂ) (c : P → ℂ)
    (hw : ∀ d j, eval x (w d j) = c d * U d j)
    (hg : eval x (rawOwnerFrame (B:=B) g).det ≠ 0) :
    (sourceOnlyMinorMatrix s g rk pos ev nb rate w).map
        (eval (Sum.elim x (fun z : L × T => Z z.1 z.2))) =
      fun p q => (eval x (rawOwnerFrame (B:=B) g).det * q.elim (fun _ => 1) c) *
        sourceOnlyPhysicalMatrix
          (fun k l => ((((rawOwnerFrame g).map (eval x))⁻¹ *
            ((rawOwnerFrame s).map (eval x))) : Matrix B B ℂ) (rk k) (pos l))
          Z ev nb rate U p q := by
  let Y (k : K) (l : L) := ((((rawOwnerFrame g).map (eval x))⁻¹ *
            ((rawOwnerFrame s).map (eval x))) : Matrix B B ℂ) (rk k) (pos l)
  let a := eval x (rawOwnerFrame (B:=B) g).det
  let xx := Sum.elim x (fun z : L × T => Z z.1 z.2)
  have hm (k : K) (l : L) :
      eval xx (sourceOnlyMiddleNumerator (T:=T) s g rk pos k l) = a * Y k l := by
    rw [sourceOnlyMiddleNumerator,eval_rename]
    change ((((rawOwnerFrame g).adjugate * rawOwnerFrame s) : Matrix B B (MvPolynomial (G × B × B) ℂ)).map (eval x)) (rk k) (pos l) = _
    rw [Matrix.map_mul,rawOwner_inv_numerator x g hg,Matrix.smul_mul]
    rfl
  ext p q
  rcases q with l|d
  · simp only [Matrix.map_apply, sourceOnlyMinorMatrix, Matrix.fromCols_apply_inl, Matrix.of_apply,
      map_mul, hm, eval_X, Sum.elim_inl, mul_one, sourceOnlyPhysicalMatrix, xx]
    change a * Y p.1 l * Z l p.2 = a * (Y p.1 l * Z l p.2)
    exact mul_assoc _ _ _
  · simp only [Matrix.map_apply, sourceOnlyMinorMatrix, Matrix.fromCols_apply_inr, Matrix.of_apply,
      map_mul,map_sum,hm,eval_C,eval_rename,eval_X,Sum.elim_inr,sourceOnlyPhysicalMatrix,xx]
    change (∑ j, (a * Y p.1 (nb d j)) * rate d j * (eval x (w d j))) * Z (ev d) p.2 =
      (a * c d) * ((∑ j, Y p.1 (nb d j) * rate d j * U d j) * Z (ev d) p.2)
    simp only [hw, ← mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
end
end RectangularH3.FirstAxes.SixOne
