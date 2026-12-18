import SplitLiteralMatrix159
import SixOneCommonSurj140
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star
open RectangularH3.SmallWide.Split159 RectangularH3.FirstAxes.SixOne
noncomputable section
variable {M N J : Type*} {b c k e : ℕ}

def jointReceiver
    (F : Matrix (Fin b) (Fin k) (MvPolynomial M ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial N ℂ))
    (Y : J → Fin b → MvPolynomial M ℂ) (Z : J → Fin c → MvPolynomial N ℂ) :
    Matrix (Fin k × Fin e) J (MvPolynomial (M ⊕ N) ℂ) :=
  literalReceiverMatrix (F.map (rename Sum.inl)) (G.map (rename Sum.inr))
    (fun j i => rename Sum.inl (Y j i)) (fun j i => rename Sum.inr (Z j i))

/-- Combining independent raw blocks uses the original polynomials,
not constantized columns or a change of the receiver's charts. -/
theorem jointReceiver_col
    (F : Matrix (Fin b) (Fin k) (MvPolynomial M ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial N ℂ))
    (Y : J → Fin b → MvPolynomial M ℂ) (Z : J → Fin c → MvPolynomial N ℂ)
    (p : M → ℂ) (q : N → ℂ) (j : J) :
    ((jointReceiver F G Y Z).map (eval (Sum.elim p q))).col j =
      pair (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
        (vecMul (fun i => eval q (Z j i)) (G.map (eval q))) := by
  unfold jointReceiver
  rw [literalReceiverMatrix_eval]
  have hF : (F.map (rename Sum.inl)).map (eval (Sum.elim p q))=F.map (eval p) := by
    ext i l
    simp only [Matrix.map_apply,eval_rename]
    rfl
  have hG : (G.map (rename Sum.inr)).map (eval (Sum.elim p q))=G.map (eval q) := by
    ext i l
    simp only [Matrix.map_apply,eval_rename]
    rfl
  rw [hF,hG]
  simp only [eval_rename,show (Sum.elim p q) ∘ Sum.inl = p from rfl,
    show (Sum.elim p q) ∘ Sum.inr = q from rfl]

theorem jointReceiver_local [Fintype J]
    (F : Matrix (Fin b) (Fin k) (MvPolynomial M ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial N ℂ))
    (Y : J → Fin b → MvPolynomial M ℂ) (Z : J → Fin c → MvPolynomial N ℂ)
    (p : M → ℂ) (q : N → ℂ)
    (h : Submodule.span ℂ (Set.range (fun j => pair (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
        (vecMul (fun i => eval q (Z j i)) (G.map (eval q)))))=⊤) :
    Function.Surjective ((jointReceiver F G Y Z).map (eval (Sum.elim p q))).mulVec := by
  change Function.Surjective ⇑((jointReceiver F G Y Z).map (eval (Sum.elim p q))).mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin,show ((jointReceiver F G Y Z).map (eval (Sum.elim p q))).col =
     _ from funext (jointReceiver_col F G Y Z p q)]
  exact h

#print axioms jointReceiver_col
#print axioms jointReceiver_local
end
end RectangularH3.SmallWide.Split168
