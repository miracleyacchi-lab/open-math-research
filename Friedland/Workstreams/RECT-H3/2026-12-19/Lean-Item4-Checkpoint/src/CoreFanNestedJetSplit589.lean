import CoreFanFoldedDerivative354

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

/-- One outer quotient jet and one inner quotient jet per owner suffice.
The discarded term lies exactly in the base inner covector plane. -/
theorem nested_flag_jet_split589 {Q I J D A : Type*}
    [Fintype Q] [Fintype I] [Fintype J] [Fintype D] [Fintype A] [DecidableEq Q] [DecidableEq I]
    (Z : Matrix Q I ℂ) (V : Matrix Q D ℂ)
    (L : Matrix I Q ℂ) (π : Matrix D Q ℂ)
    (B : Matrix I J ℂ) (K : Matrix I A ℂ) (R : Matrix J I ℂ) (S : Matrix A I ℂ)
    (dZ : Matrix Q I ℂ) (dF : Matrix Q J ℂ)
    (hOuter : Z*L+V*π=1) (hInner : B*R+K*S=1)
    (hRelative : π*dF=(π*dZ)*B) :
    dF=V*(π*dZ)*B+Z*K*(S*L*dF)+Z*B*(R*L*dF) := by
  have h₀ : dF=Z*(L*dF)+V*(π*dF) := by
    calc
      dF = (Z*L+V*π)*dF := by rw [hOuter,Matrix.one_mul]
      _ = _ := by rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  have h₁ : L*dF=B*(R*L*dF)+K*(S*L*dF) := by
    calc
      L*dF = (B*R+K*S)*(L*dF) := by rw [hInner,Matrix.one_mul]
      _ = _ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
  calc
    dF = Z*(L*dF)+V*(π*dF) := h₀
    _ = V*(π*dZ)*B+Z*K*(S*L*dF)+Z*B*(R*L*dF) := by
      rw [h₁,hRelative,Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      abel

/-- In the actual evaluation the discarded inner-basis velocity vanishes,
so the coordinate formula retains exactly the physical covector jet. -/
theorem nested_flag_jet_evaluation589 {Q : Type} [Fintype Q] {k w g E : ℕ}
    (Z : Matrix Q (Fin (w+g)) ℂ) (V : Matrix Q (Fin (E-(w+g))) ℂ)
    (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (K : Fin k → Matrix (Fin (w+g)) (Fin w) ℂ)
    (X : FanFlagCoords277 ℂ k w g E)
    (G : Fin k → Matrix (Fin g) (Fin g) ℂ)
    (dF : Fin k → Matrix Q (Fin g) ℂ)
    (hF : ∀ i, dF i=V*(Matrix.of X.1)*B i+Z*K i*(Matrix.of (X.2 i))+Z*B i*G i)
    (p : Q → ℂ) (i : Fin k) (j : Fin g)
    (hp : ∀ j, p ⬝ᵥ (Z*B i).col j=0) :
    p ⬝ᵥ (dF i).col j =
      ∑ q, p q * fanHighCovectorJet354 (fun a q => Z q a) (fun l q => V q l)
        (fun i j a => B i a j) (fun i d a => K i a d) X i j q := by
  classical
  have hg : p ⬝ᵥ (Z*B i*G i).col j=0 := by
    rw [show (Z*B i*G i).col j=(Z*B i) *ᵥ (G i).col j from rfl,dotProduct_mulVec]
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro a _
    have h : (p ᵥ* (Z*B i)) a=0 := hp a
    rw [h,zero_mul]
  have he (q : Q) : (V*(Matrix.of X.1)*B i+Z*K i*(Matrix.of (X.2 i))) q j =
      fanHighCovectorJet354 (fun a q => Z q a) (fun l q => V q l)
        (fun i j a => B i a j) (fun i d a => K i a d) X i j q := by
    rw [Matrix.add_apply,Matrix.mul_assoc Z]
    simp only [Matrix.mul_apply,Matrix.of_apply,fanHighCovectorJet354,Finset.sum_add_distrib,mul_comm]
    abel
  rw [hF]
  change p ⬝ᵥ ((V*(Matrix.of X.1)*B i+Z*K i*(Matrix.of (X.2 i))).col j + (Z*B i*G i).col j)=_
  rw [dotProduct_add,hg,add_zero]
  unfold dotProduct
  exact Finset.sum_congr rfl fun q _ => congrArg (p q * ·) (he q)

#print axioms nested_flag_jet_split589
#print axioms nested_flag_jet_evaluation589
end
end RectangularH3.FortyEight.SmallWide
