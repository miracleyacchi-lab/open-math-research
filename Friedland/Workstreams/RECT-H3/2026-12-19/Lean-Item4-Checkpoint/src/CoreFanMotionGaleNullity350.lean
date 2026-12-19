import CoreFanMotionSupport296
import CoreFanMotionGaleDescend349

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

def seedTensorWord350 {a b c : ℕ} {R : Type*}
    (Z : Matrix (Fin c) R ℂ) :
    (Fiber293 a b c → ℂ) →ₗ[ℂ] Matrix (Fin a × Fin b) R ℂ where
  toFun u := slices293 u * Z
  map_add' u v := by
    rw [show slices293 (u+v)=slices293 u+slices293 v from rfl,Matrix.add_mul]
  map_smul' d u := by
    exact Matrix.smul_mul d (slices293 u) Z

theorem seedTensorWord_inj350 {a b c : ℕ} {R : Type*}
    [Fintype R] (Z : Matrix (Fin c) R ℂ) (hZ : Z.rank=c) :
    Function.Injective (seedTensorWord350 (a:=a) (b:=b) Z) := by
  classical
  have hTop : LinearMap.range Z.mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Z.rank = _
    rw [hZ,Module.finrank_pi,Fintype.card_fin]
  have hSurj := LinearMap.range_eq_top.mp hTop
  intro u v huv
  change slices293 u * Z=slices293 v * Z at huv
  funext ⟨p,k⟩
  obtain ⟨w,hw⟩ := hSurj (Pi.single k 1)
  change Z *ᵥ w=Pi.single k 1 at hw
  have he := congrArg (fun M : Matrix (Fin a × Fin b) R ℂ => M *ᵥ w) huv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,hw,Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at he
  exact congrFun he p

def seedCoeffWord350 {R V : Type*} {D : R → Type*} [∀ i, Fintype (D i)]
    (B : (i : R) → D i → V → ℂ) :
    (((i : R) × D i) → ℂ) →ₗ[ℂ] Matrix V R ℂ where
  toFun g := pairValues B (asColumn133 g)
  map_add' g f := by
    ext p i
    simp [pairValues,asColumn133,mul_add,Finset.sum_add_distrib]
  map_smul' d g := by
    ext p i
    simp only [pairValues,asColumn133,Matrix.of_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.smul_apply,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

theorem seedCoeffWord_inj350 {R V : Type*} {D : R → Type*} [∀ i, Fintype (D i)]
    (Kp : R → Submodule ℂ (V → ℂ)) (b : (i : R) → Basis (D i) ℂ (Kp i)) :
    Function.Injective (seedCoeffWord350 (fun i j => (b i j).val)) := by
  classical
  intro g f h
  funext ⟨i,j⟩
  have hb (w : ((i : R) × D i) → ℂ) :
      ((∑ k, w ⟨i,k⟩ • b i k : Kp i) : V → ℂ) =
      (seedCoeffWord350 (fun i j => (b i j).val) w).col i := by
    funext p
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    change ∑ k, w ⟨i,k⟩ * (b i k).val p = ∑ k, (b i k).val p*w ⟨i,k⟩
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have he : (∑ k, g ⟨i,k⟩ • b i k) = (∑ k, f ⟨i,k⟩ • b i k) := by
    apply Subtype.ext
    rw [hb,hb,h]
  have he' := congrArg (fun v => (b i).repr v j) he
  simpa [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using he'

theorem seedCoeffWord_of_columns350 {R V : Type*}
    {D : R → Type*} [∀ i, Fintype (D i)]
    (Kp : R → Submodule ℂ (V → ℂ)) (b : (i : R) → Basis (D i) ℂ (Kp i))
    (F : Matrix V R ℂ) (hF : ∀ i, F.col i ∈ Kp i) :
    ∃ w : ((i : R) × D i) → ℂ, seedCoeffWord350 (fun i j => (b i j).val) w=F := by
  classical
  let v (i : R) : Kp i := ⟨F.col i,hF i⟩
  refine ⟨fun q => (b q.1).repr (v q.1) q.2,?_⟩
  ext p i
  have hh := congrArg (fun y : Kp i => y.val p) ((b i).sum_repr (v i))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hh
  change ∑ k, (b i k).val p * (b i).repr (v i) k = F p i
  rw [show F p i=(v i).val p from rfl,← hh]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem gale_coeff_relation_iff350 {H R V : Type*} [Fintype R] [Fintype V]
    {D : R → Type*} [∀ i,Fintype (D i)]
    (B : (i : R) → D i → V → ℂ) (Γ : Matrix H R ℂ)
    (w : ((i : R) × D i) → ℂ) :
    (fixedPairGale B Γ).mulVec w=0 ↔ seedCoeffWord350 B w * Γ.transpose=0 := by
  have h (i : H) (p : V) :
      ((fixedPairGale B Γ).mulVec w) (i,p) =
        (seedCoeffWord350 B w * Γ.transpose) p i := by
    change (fixedPairGale B Γ * asColumn133 w) (i,p) ()=_
    rw [fixedPairGale_row]
    simp only [seedCoeffWord350, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Matrix.transpose_apply, pairValues, Matrix.of_apply, asColumn133,mul_comm]
  constructor
  · intro h₀
    ext p i
    rw [← h,h₀]
    rfl
  · intro h₀
    funext ⟨i,p⟩
    rw [h,h₀]
    rfl

set_option maxHeartbeats 1300000 in
/-- Gale nullity is literal Jacobian nullity at these actual physical third
marks. Both sides are identified with exactly the same space of words. -/
theorem fixed_gale_nullity_eq_literal350 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H] (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (Γ : Matrix H (H ⊕ Fin c) ℂ)
    (hZ : (literalThird343 s m).rank=c)
    (hK : LinearMap.ker (literalThird343 s m).mulVecLin=galeRelation Γ)
    {D : H ⊕ Fin c → Type*} [∀ i,Fintype (D i)]
    (bas : (i : H ⊕ Fin c) → Basis (D i) ℂ (seedPairSpace343 m (s i))) :
    finrank ℂ (LinearMap.ker (fixedPairGale (fun i j => (bas i j).val) Γ).mulVecLin) =
      finrank ℂ (LinearMap.ker (literalJac293 m).mulVecLin) := by
  classical
  let Z := literalThird343 s m
  let Kp := fun i => seedPairSpace343 m (s i)
  let B := fun i j => (bas i j).val
  let G := LinearMap.ker (fixedPairGale B Γ).mulVecLin
  let J := LinearMap.ker (literalJac293 m).mulVecLin
  let A := seedTensorWord350 (a:=a) (b:=b) Z
  let F := seedCoeffWord350 B
  have heq : G.map F=J.map A := by
    ext y
    simp only [G,J,Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hk : fixedPairGale B Γ*asColumn133 w=0 := by
        ext p u
        cases u
        exact congrFun hw p
      obtain ⟨C,hC,hj⟩ := any_gale_word_descends_actual349 s m Γ hZ hK B
        (fun i j => (bas i j).property) (asColumn133 w) hk
      exact ⟨fun q => C q.1 q.2,hj,hC⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨w,hw⟩ := seedCoeffWord_of_columns350 Kp bas (A u)
        (fun i => literal_seed_readout_mem343 s m (slices293 u) hu i)
      refine ⟨w, (gale_coeff_relation_iff350 B Γ w).mpr ?_,hw⟩
      change F w * Γ.transpose=0
      rw [hw]
      change (slices293 u*Z)*Γ.transpose=0
      have hz : Z*Γ.transpose=0 := by
        have h := LinearMap.range_le_ker_iff.mp hK.ge
        change Z.mulVecLin.comp Γ.transpose.mulVecLin=0 at h
        rw [← Matrix.mulVecLin_mul] at h
        ext i j
        have he := congrFun (DFunLike.congr_fun h (Pi.single j 1)) i
        rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] at he
        exact he
      rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
  have h₁ := (Submodule.equivMapOfInjective F (seedCoeffWord_inj350 Kp bas) G).finrank_eq
  have h₂ := (Submodule.equivMapOfInjective A (seedTensorWord_inj350 Z hZ) J).finrank_eq
  calc
    finrank ℂ G = finrank ℂ (G.map F) := h₁
    _ = finrank ℂ (J.map A) := congrArg (fun S : Submodule ℂ (Matrix (Fin a × Fin b) (H ⊕ Fin c) ℂ) => finrank ℂ S) heq
    _ = finrank ℂ J := h₂.symm

#print axioms fixed_gale_nullity_eq_literal350
end
end RectangularH3.FortyEight.SmallWide
