import SixOneRawPivotPolynomial
import SixOneActualLimitPhysical
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.FirstAxes.SixOne
open MvPolynomial Matrix
open scoped BigOperators Matrix
noncomputable section

/-- One ring for owner frames, shared original third marks, completion
columns of the individual quotient frames, nodes and speeds. -/
abbrev ReceiverParams (G B C L : Type*) :=
  (G × B × B) ⊕ ((L × C) ⊕ ((G × C × C) ⊕ (L ⊕ (L × G))))

def liftOwnerPoly {G B C L : Type*} :
    MvPolynomial (G × B × B) ℂ →ₐ[ℂ] MvPolynomial (ReceiverParams G B C L) ℂ :=
  MvPolynomial.rename Sum.inl

theorem liftOwnerPoly_eval {G B C L : Type*}
    (p : ReceiverParams G B C L → ℂ) (W : MvPolynomial (G × B × B) ℂ) :
    eval p (liftOwnerPoly W) = eval (p ∘ Sum.inl) W := by
  simpa only [liftOwnerPoly, MvPolynomial.eval_rename]

def literalMiddleNumerator {G B C L : Type*} [Fintype B] [DecidableEq B]
    (g sender : G) (i j : B) : MvPolynomial (ReceiverParams G B C L) ℂ :=
  liftOwnerPoly (((rawOwnerFrame (B:=B) g).adjugate * rawOwnerFrame sender :
    Matrix B B (MvPolynomial (G × B × B) ℂ)) i j)

def literalZ {G B C L : Type*} (l : L) (r : C) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  X (.inr (.inl (l,r)))

def literalThirdFrame {G B C L : Type*} (g : G) (removed : C → Option L) :
    Matrix C C (MvPolynomial (ReceiverParams G B C L) ℂ) :=
  Matrix.of fun r c => (removed c).elim (X (.inr (.inr (.inl (g,r,c))))) (fun l => literalZ l r)

theorem literalThirdFrame_removed {G B C L : Type*} (g : G)
    (removed : C → Option L) (c : C) (l : L) (h : removed c = some l) :
    (literalThirdFrame (B:=B) g removed).col c = literalZ l := by
  funext r
  simp [Matrix.col,literalThirdFrame,h]

def literalThirdNumerator {G B C L : Type*} [Fintype C] [DecidableEq C]
    (g : G) (removed : C → Option L) (l : L) (r : C) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  (literalThirdFrame (B:=B) g removed).adjugate.mulVec (literalZ l) r

def literalNode {G B C L : Type*} (j : L) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  X (.inr (.inr (.inr (.inl j))))

def literalSpeed {G B C L : Type*} (j : L) (g : G) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  X (.inr (.inr (.inr (.inr (j,g)))))

/-- The only denominators in an eta=0 derivative column are same-packet
node differences. We use 1 on cross-packet terms, which are already 0. -/
def literalZeroDen {G B C L : Type*} (same : Bool) (i j : L) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  if same then literalNode j-literalNode i else 1

def literalZeroNum {G B C L : Type*} (same : Bool) (i j : L) (g : G) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  if same then literalSpeed j g-literalSpeed i g else 0

def literalZeroDerivativeNumerator {G B C L J : Type*}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
    (src g : G) (owner : L) (nb : J → L) (mcol : J → B)
    (removed : C → Option L) (k : B) (t : C) (same : J → Bool)
    (weight : J → MvPolynomial (G × B × B) ℂ) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  literalThirdNumerator (B:=B) g removed owner t *
    ∑ j, literalMiddleNumerator (C:=C) (L:=L) g src k (mcol j) *
      liftOwnerPoly (weight j) * literalZeroNum (B:=B) (C:=C) (same j) owner (nb j) g *
      (∏ v ∈ Finset.univ.erase j, literalZeroDen (G:=G) (B:=B) (C:=C) (same v) owner (nb v))

theorem literalZeroDerivativeNumerator_eval {G B C L J : Type*}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
    (p : ReceiverParams G B C L → ℂ)
    (src g : G) (owner : L) (nb : J → L) (mcol : J → B)
    (removed : C → Option L) (k : B) (t : C) (same : J → Bool)
    (weight : J → MvPolynomial (G × B × B) ℂ)
    (hd : ∀ j, eval p (literalZeroDen (same j) owner (nb j)) ≠ 0) :
    eval p (literalZeroDerivativeNumerator src g owner nb mcol removed k t same weight) =
      eval p (literalThirdNumerator g removed owner t) *
      (∏ j,eval p (literalZeroDen (same j) owner (nb j))) *
      ∑ j, eval p (literalMiddleNumerator (C:=C) (L:=L) g src k (mcol j)) *
        eval (p ∘ Sum.inl) (weight j) *
        (eval p (literalZeroNum (same j) owner (nb j) g) /
          eval p (literalZeroDen (same j) owner (nb j))) := by
  rw [literalZeroDerivativeNumerator,map_mul,mul_assoc,map_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,map_prod,liftOwnerPoly_eval]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun v => eval p (literalZeroDen (same v) owner (nb v))) (Finset.mem_univ j)]
  field_simp [hd j]
  <;> ring

end
end RectangularH3.FirstAxes.SixOne
