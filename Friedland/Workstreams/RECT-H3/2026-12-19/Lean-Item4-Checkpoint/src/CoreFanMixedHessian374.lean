import CoreFanFullStationaryTangent365
import CoreFanFullStationaryRank364
import CoreFanRawWord307

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

def mixedHess374 {a b : ℕ} (F : Fin a × Fin b → ℂ) :
    Matrix (PairArm300 a b) (PairArm300 a b) ℂ :=
  Matrix.of fun s t => match s,t with
    | .inl j,.inr k | .inr k,.inl j => F (j,k)
    | _,_ => 0

theorem mixed_hess_add374 {a b : ℕ} (F G : Fin a × Fin b → ℂ) :
    mixedHess374 (F+G)=mixedHess374 F+mixedHess374 G := by
  ext (j|j) (k|k) <;> simp [mixedHess374]

theorem mixed_hess_smul374 {a b : ℕ} (t : ℂ) (F : Fin a × Fin b → ℂ) :
    mixedHess374 (t • F)=t • mixedHess374 F := by
  ext (j|j) (k|k) <;> simp [mixedHess374]

theorem mixed_hess_literal374 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) :
    literalHessMatrix362 m T i=mixedHess374 (T *ᵥ m.z i) := by
  ext (j|j) (k|k) <;> simp [literalHessMatrix362,hessianPoly300,
    literalMarkPack294,mixedHess374,Matrix.mulVec,dotProduct,Matrix.map_apply]

def mixedActualRadical374 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) (η : PairArm300 a b → ℂ) : Prop :=
  η ∈ LinearMap.ker (literalBorderFirst365 m T i) ∧
  ∀ v ∈ LinearMap.ker (literalBorderFirst365 m T i),
    (literalHessMatrix362 m T i *ᵥ η) ⬝ᵥ v=0

/-- Exact same-incidence compatibility for transferring a common radical
from the support to the enlarged outer flag. The generic common-radical
input is only tested on the original Gram chart. -/
def mixedCommonOnGram374 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (i : Fin r)
    (g : MvPolynomial (Arm293 a b c r ⊕ J) ℂ) : Prop :=
  ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (x : Arm293 a b c r ⊕ J → ℂ),
    eval x g≠0 → x ∘ Sum.inl=literalMarkPack294 m →
    (fun p => eval x (fanRawWord307 s p))=(fun p => T p.1 p.2) →
    ∀ (u : Fin c → ℂ), (fixedPairMatrix364 m i*T) *ᵥ u=0 →
    ∀ η : PairArm300 a b → ℂ, mixedActualRadical374 m T i η →
    ∀ v ∈ LinearMap.ker (literalBorderFirst365 m T i),
      (mixedHess374 (T *ᵥ u) *ᵥ η) ⬝ᵥ v=0

#print axioms mixed_hess_literal374
end
end RectangularH3.FortyEight.SmallWide
