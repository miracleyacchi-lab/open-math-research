import CoreFanContactExtended308
import CoreFanMotionLift286

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Polynomial RectangularH3.Projective.MotionLift
noncomputable section
variable {a b c r : ℕ}

/-- With the first two factors fixed, the actual border is linear in
the conormal and in its already-read marked word. In particular the
Hessian does not require a separate derivative of third mark coordinates. -/
def frozenWordBorder542 {K : Type*} [CommRing K]
    (P : Matrix (Fin a × Fin b) (PairArm300 a b) K)
    (T : Matrix (Fin a × Fin b) (Fin c) K) (W : Fin a × Fin b → K) :
    Matrix (Row302 a b c) (Col302 a b c) K :=
  Matrix.fromBlocks (T.transpose*P) 0
    (Matrix.of fun u v => match u,v with
      | .inl i,.inr j | .inr j,.inl i => W (i,j)
      | _,_ => 0) (-(T.transpose*P).transpose)

def frozenWordStack542 {K : Type*} [CommRing K]
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) K)
    (T : Matrix (Fin a × Fin b) (Fin c) K) (W : Matrix (Fin a × Fin b) (Fin r) K) :
    Matrix (Fin r × Row302 a b c) (Frame302 a b c r) K :=
  Matrix.of fun p q => match q with
    | .inl (j,s) => if p.1=j then frozenWordBorder542 (P p.1) T (W.col p.1) p.2 s else 0
    | .inr _ => 0

theorem frozen_word_stack_coeff542 {K : Type*} [Field K]
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) K)
    (T : Matrix (Fin a × Fin b) (Fin c) K[X]) (W : Matrix (Fin a × Fin b) (Fin r) K[X]) :
    pCoeff 1 (frozenWordStack542 (fun i => (P i).map Polynomial.C) T W) =
      frozenWordStack542 P (pCoeff 1 T) (pCoeff 1 W) := by
  classical
  have hT (i : Fin r) : pCoeff 1 (T.transpose*(P i).map Polynomial.C)=(pCoeff 1 T).transpose*P i := by
    have h0 : pCoeff 0 ((P i).map Polynomial.C)=P i := by ext; simp [pCoeff]
    have h1 : pCoeff 1 ((P i).map Polynomial.C)=0 := by ext; simp [pCoeff]
    rw [pCoeff_mul_one,h0,h1,Matrix.mul_zero,add_zero]
    rfl
  apply Matrix.ext
  rintro ⟨i,j⟩ (⟨k,s⟩|k)
  · by_cases hij : i=k
    · subst k
      cases j <;> cases s
      · simpa only [frozenWordStack542,Matrix.of_apply,pCoeff,if_pos rfl,
          frozenWordBorder542,Matrix.fromBlocks_apply₁₁,if_true] using congrFun (congrFun (hT i) _) _
      · simp [frozenWordStack542,frozenWordBorder542,pCoeff]
      · rename_i j s
        cases j <;> cases s <;> simp [frozenWordStack542,frozenWordBorder542,pCoeff,Matrix.col]
      · rename_i j s
        have hh := congrFun (congrFun (hT i) s) j
        simp only [frozenWordStack542,Matrix.of_apply,pCoeff,
          frozenWordBorder542,Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,
          Matrix.transpose_apply,Polynomial.coeff_neg,if_true]
        exact congrArg Neg.neg hh
    · simp [frozenWordStack542,pCoeff,hij]
  · simp [frozenWordStack542,pCoeff]

#print axioms frozen_word_stack_coeff542
end
end RectangularH3.FortyEight.SmallWide
