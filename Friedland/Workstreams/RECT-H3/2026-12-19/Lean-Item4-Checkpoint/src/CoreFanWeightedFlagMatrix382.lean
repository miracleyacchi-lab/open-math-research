import CoreFanContactExtended308
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The actual extended contact annihilator and each of its pair-tangent
intersections are kernels of polynomial matrices on one principal open.
Use the true contact frame provided by the existing extended equations. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
open scoped Matrix
noncomputable section

theorem fan_weighted_dual_ker_transpose382 {K P H : Type*}
    [Field K] [Fintype P] [Fintype H] [DecidableEq P]
    (U : Matrix P H K) (g : P → K) :
    U.transpose *ᵥ g=0 ↔ (dotProductEquiv K P) g∈(range U.mulVecLin).dualAnnihilator := by
  classical
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro hg _ ⟨w,rfl⟩
    change g ⬝ᵥ (U *ᵥ w)=0
    have h := Matrix.dotProduct_transpose_mulVec U w g
    rw [hg,dotProduct_zero] at h
    exact h.symm
  · intro hg
    funext j
    have h := hg (U *ᵥ Pi.single j 1) (mem_range_self _ _)
    change g ⬝ᵥ (U *ᵥ Pi.single j 1)=0 at h
    have he := Matrix.dotProduct_transpose_mulVec U (Pi.single j 1) g
    rw [h,single_dotProduct,one_mul] at he
    exact he


def fanWeightedFlagStack382 {a b c r d : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ)) (i : Fin r) :
    Matrix (Fin d ⊕ PairArm300 a b) (Fin a × Fin b) (MvPolynomial σ ℂ) :=
  Matrix.of fun p q => Sum.elim (fun k => B k q) (fun l => extendedPair308 e i q l) p

theorem fan_weighted_flag_matrix382 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) :
    ∃ d, ∃ B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ),
      Generic (fun x : σ → ℂ =>
        (∀ g : Fin a × Fin b → ℂ,
          (B.map (eval x)) *ᵥ g = 0 ↔ (dotProductEquiv ℂ (Fin a × Fin b)) g ∈
            (extendedContact308 e f x).dualAnnihilator) ∧
        ∀ i (g : Fin a × Fin b → ℂ),
          ((fanWeightedFlagStack382 e B i).map (eval x)) *ᵥ g = 0 ↔
            (dotProductEquiv ℂ (Fin a × Fin b)) g ∈
              (extendedContact308 e f x).dualAnnihilator ⊓
                (range ((extendedPair308 e i).map (eval x)).mulVecLin).dualAnnihilator) := by
  classical
  obtain ⟨d,P,hP⟩ := fan_extended_contact_polynomial308 e f
  obtain ⟨n,U,hU⟩ := fan_kernel_frame287 P
  refine ⟨n,U.transpose,(hP.and hU).mono ?_⟩
  intro x ⟨hx,hx'⟩
  have hbase (g : Fin a × Fin b → ℂ) :
      (U.transpose.map (eval x)) *ᵥ g = 0 ↔
        (dotProductEquiv ℂ (Fin a × Fin b)) g∈(extendedContact308 e f x).dualAnnihilator := by
    rw [Matrix.transpose_map,fan_weighted_dual_ker_transpose382,hx',hx]
  refine ⟨hbase,fun i g => ?_⟩
  let A := (extendedPair308 e i).map (eval x)
  have hstack : ((fanWeightedFlagStack382 e U.transpose i).map (eval x)) *ᵥ g =
      Sum.elim ((U.transpose.map (eval x)) *ᵥ g) (A.transpose *ᵥ g) := by
    funext k
    cases k <;> rfl
  rw [hstack]
  constructor
  · intro hg
    have h₁ : (U.transpose.map (eval x)) *ᵥ g=0 := funext fun k => congrFun hg (.inl k)
    have h₂ : A.transpose *ᵥ g=0 := funext fun k => congrFun hg (.inr k)
    exact ⟨(hbase g).mp h₁,(fan_weighted_dual_ker_transpose382 A g).mp h₂⟩
  · rintro ⟨h₁,h₂⟩
    have g₁ := (hbase g).mpr h₁
    have g₂ := (fan_weighted_dual_ker_transpose382 A g).mpr h₂
    rw [g₁,g₂]
    funext k
    cases k <;> rfl

#print axioms fan_weighted_flag_matrix382
end
end RectangularH3.FortyEight.SmallWide
