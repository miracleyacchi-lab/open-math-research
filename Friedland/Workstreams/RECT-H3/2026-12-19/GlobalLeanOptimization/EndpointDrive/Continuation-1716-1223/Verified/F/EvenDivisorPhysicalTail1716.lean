import EvenDivisorEq24Source1716
import EvenDivisorJointEq24Tail1550
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Four.V24 RectangularH3.Contact
open scoped BigOperators Matrix
noncomputable section

/-- Actual full marked source Eq.24, then the old joint kernel/tail
consumer on the same P, Y, ζ and original prior values. -/
theorem physical_eq24_tail_zero1716 {a B c r m k l q R N : ℕ}
    (J : Fin m ↪ Fin r) (T : Fin r → ℂ)
    (ζ : Fin m → Fin l → ℂ) (Y : Matrix (Fin B) (Fin m) ℂ)
    (G : Fin q → Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (P : Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (F : (Fin l → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (X : Fin m → Fin q → Fin k → ℂ)
    (e1 e2 e : Fin a → ℂ) (E : Fin q → Fin a → ℂ)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin B → ℂ) (z : Fin r → Fin c → ℂ)
    (u : ℕ) (ε lam : ℂ) (hlam : lam ≠ 0) (ht : Function.Injective (T ∘ J))
    (hy : ∀ j b, y (J j) b = Y b j)
    (hPlane : ∀ j h, x (J j) h = e1 h + T (J j) * e2 h)
    (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ)
    (hG : ∀ i g (v : Fin B → ℂ),
      Φ (fun (h,b,f) => E g h * v b * z (J i) f) =
        dotProduct (X i g) (fun r => ∑ b, G g r (0,b) * v b))
    (hP : ∀ i (v : Fin B → ℂ),
      Φ (fun (h,b,f) => e h * v b * z (J i) f) =
        dotProduct (F (ζ i)) (fun r => ∑ b, P r (0,b) * v b))
    (hOrd : ∀ i g, Φ (fun (h,b,f) => E g h * Y b i * z (J i) f) = 0)
    (hOrdE : ∀ i, Φ (fun (h,b,f) => e h * Y b i * z (J i) f) = 0)
    (hTan : ∀ i (w : Fin m → ℂ), Y.mulVec w = 0 →
      Φ ((tangentMatrix (fun j h => x j h + lam * ((∑ g, E g h * T j^2) + ε * e h * T j^u))
        y z).mulVec
        (evenDivisorDependency1225 T (Function.extend J w (fun _ => 0)) e2 y z (J i))) = 0)
    (he : ε ≠ 0)
    (w : Fin R → Fin m → PriorCols1550 m q → ℂ)
    (hW : ∀ j i, (priorTest1550 (T ∘ J) Y G i).mulVec (w j i) = 0)
    (hQOrd : ∀ h : Fin 2, ∀ i, dotProduct (F (ζ i)) (fun r => ∑ b,P r (h,b)*Y b i)=0)
    (hPriorOrd : ∀ i g h, dotProduct (X i g) (fun r => ∑ b,G g r (h,b)*Y b i)=0)
    (Z : Fin N → Fin l → ℂ) (YY : Fin N → Fin B → ℂ)
    (hExtra : ∀ i, dotProduct (F (Z i)) (evenPencilBlock1442 P 0 *ᵥ YY i)=0 ∧
      dotProduct (F (Z i)) (evenPencilBlock1442 P 1 *ᵥ YY i)=0)
    (hTail : prefixSolution1442 (markedResidual1520 (jointTests1550 (T ∘ J) ζ Y w u P))
      (evenPencilBlock1442 P 0).mulVecLin (evenPencilBlock1442 P 1).mulVecLin Z YY N=⊥) :
    F=0 := by
  have hEq24 := physical_eq24_source_read1716 J T ζ Y G P F X e1 e2 e E x y z u ε lam
    hlam ht hy hPlane Φ hG hP hOrd hOrdE hTan
  exact joint_eq24_tail_zero1550 (T ∘ J) ζ Y G w u P F X ε he hW hQOrd hPriorOrd hEq24 Z YY hExtra hTail
end
end RectangularH3.EvenDivisor
