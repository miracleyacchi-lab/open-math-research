import CoreFanCommonHighJet591
import CoreFanPointwisePhysicalUpper566
import CoreFanOuterMotionCoordinates595

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

theorem common_high_test_surjective596 {Q : Type} [Fintype Q] [DecidableEq Q] {k w g : ℕ}
    (Z : Matrix Q (Fin (w+g)) ℂ) (L : Matrix (Fin (w+g)) Q ℂ)
    (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (R : Fin k → Matrix (Fin g) (Fin (w+g)) ℂ)
    (hL : L*Z=1) (hR : ∀ i, R i*B i=1) :
    ∀ i, Function.Surjective (fanHighTest354 (fun a q => Z q a) (fun i j a => B i a j) i) := by
  intro i
  have h : (R i*L)*(Z*B i)=1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L,hL,Matrix.one_mul,hR]
  have ht : (Z*B i).transpose*(R i*L).transpose=1 := by
    rw [← Matrix.transpose_mul,h,Matrix.transpose_one]
  have he (p : Q → ℂ) :
      fanHighTest354 (fun a q => Z q a) (fun i j a => B i a j) i p =
        (Z*B i).transpose *ᵥ p := by
    funext j
    simp [fanHighTest354,Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm]
  intro y
  refine ⟨(R i*L).transpose *ᵥ y,?_⟩
  rw [he,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]

/-- Last high-contact rank comparison using the common coordinates of
591. Each real direction supplies only its own pair of differentiated
sections. The chart of the vertical direction is the outer projection,
so it charges precisely the same finite-dimensional coordinate space. -/
theorem high_chart_pointwise_charge596
    {a b c w g k p s n : ℕ} {O T U C : Type} [Fintype C] [Fintype O] [DecidableEq O]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hk : k≤L a b-w) (hCell : Fintype.card C=k*(L a b-k+1))
    (hFee : coreFanFee276 a b c w g (k*(L a b-w-k+1)*g))
    (mark : Fin k ↪ Fin p) (F : FanPrivate344 (Fin k) O (Fin n))
    (P : Fin k → Matrix (Fin n) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) × range (fanPrivateProject344 F P)))
    (hJ : Function.Surjective J)
    (cells : C ↪ PhysicalMixedCell387 mark s n) (owner : C → Fin k) (base : C → O → ℂ)
    (Z : Matrix O (Fin (w+g)) ℂ) (V : Matrix O (Fin (deficit a b c-(w+g))) ℂ)
    (L₀ : Matrix (Fin (w+g)) O ℂ) (π : Matrix (Fin (deficit a b c-(w+g))) O ℂ)
    (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (K : Fin k → Matrix (Fin (w+g)) (Fin w) ℂ)
    (R : Fin k → Matrix (Fin g) (Fin (w+g)) ℂ)
    (S : Fin k → Matrix (Fin w) (Fin (w+g)) ℂ)
    (hOuter : Z*L₀+V*π=1) (hInner : ∀ i, B i*R i+K i*S i=1)
    (hL : L₀*Z=1) (hR : ∀ i, R i*B i=1)
    (hBase : ∀ i j, base i ⬝ᵥ (Z*B (owner i)).col j=0)
    (dZ : U →ₗ[ℂ] Matrix (Fin (deficit a b c-(w+g))) (Fin (w+g)) ℂ)
    (hCharge : 1+expected a b c*w≤finrank ℂ (range dZ)+c*(w+g))
    (hReal : ∀ v : T × PhysicalPrivateGen388 k n,
      ∃ (A : Matrix O (Fin (w+g)) ℂ) (H : Fin k → Matrix O (Fin g) ℂ),
        (∀ i, π*H i=(π*A)*B i) ∧
        ∀ i j, physicalMixedRestoreDerivative388 mark F P J v (cells i) ⬝ᵥ
          (Z*B (owner i)).col j + base i ⬝ᵥ (H (owner i)).col j=0)
    (hVert : ∀ u : U,
      ∃ (A : Matrix O (Fin (w+g)) ℂ) (H : Fin k → Matrix O (Fin g) ℂ),
        π*A=dZ u ∧ (∀ i, π*H i=(π*A)*B i) ∧
        ∀ i j, base i ⬝ᵥ (H (owner i)).col j=0) :
    CoreFanChargedObstruction206 a b c := by
  let motion := fanHighMotion354 owner base (fun a q => Z q a) (fun l q => V q l)
    (fun i j a => B i a j) (fun i d a => K i a d)
  let test := fanHighTest354 (fun a q => Z q a) (fun i j a => B i a j)
  let flag : FanFlagCoords277 ℂ k w g (deficit a b c) →ₗ[ℂ]
      Matrix (Fin (deficit a b c-(w+g))) (Fin (w+g)) ℂ :=
    { toFun := fun X => Matrix.of X.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine physical_high_charged_pointwise566 hw hwL hg hE hk hCell hFee mark F P J hJ cells owner test
    (common_high_test_surjective596 Z L₀ B R hL hR) motion flag dZ ?_ ?_ hCharge ?_
  · intro v
    obtain ⟨A,H,hRel,hC⟩ := hReal v
    obtain ⟨X,_,hX⟩ := common_high_flag_jet591 owner base
      (fun i => physicalMixedRestoreDerivative388 mark F P J v (cells i)) Z V L₀ π B K R S A H
      hOuter hInner hRel hBase hC
    exact ⟨X,hX⟩
  · intro u
    obtain ⟨A,H,ha,hRel,hC⟩ := hVert u
    obtain ⟨X,hx,hX⟩ := common_high_flag_jet591 owner base 0 Z V L₀ π B K R S A H
      hOuter hInner hRel hBase (fun i j => by simpa only [Pi.zero_apply,zero_dotProduct,zero_add] using hC i j)
    have hm : motion X=0 := by
      change coreCellEval275 owner test 0 + motion X=0 at hX
      rwa [map_zero,zero_add] at hX
    refine ⟨X,hm,?_⟩
    change Matrix.of X.1=dZ u
    exact congrArg Matrix.of (hx.trans ha)
  rw [fan_flag_coords_finrank277]

#print axioms high_chart_pointwise_charge596
end
end RectangularH3.FortyEight.SmallWide
