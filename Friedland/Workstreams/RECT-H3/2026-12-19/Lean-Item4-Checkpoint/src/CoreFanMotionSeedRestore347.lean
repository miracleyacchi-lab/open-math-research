import CoreFanMotionSeedNormalize341
import CoreFanMotionPackCurve324

namespace RectangularH3.Projective.MotionLift
open Matrix Polynomial
noncomputable section
variable {K H W V : Type*} [Field K] [Fintype H] [DecidableEq H] [Fintype W]
  [DecidableEq W] [Fintype V] {D : H ⊕ W → Type*} [∀ i, Fintype (D i)]

/-- Restore the physical fixed-pair arc to the exact third coordinates of the
original seed. In particular its conormal is the actual original seed tensor,
not the normalized tensor in a different coordinate system. -/
theorem actual_gale_arc_restores_seed347
    (B : (i : H ⊕ W) → D i → V → K)
    (Z : Matrix W (H ⊕ W) K) (C₀ : Matrix V W K)
    (f g : Matrix ((i : H ⊕ W) × D i) Unit K)
    (hS : IsUnit (Z.submatrix _root_.id Sum.inr).det)
    (hf : pairValues B f=C₀*Z)
    (hMax : ∀ Λ : Matrix H (H ⊕ W) K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B (normalizedSeedGale341 Z)).rank)
    (hg : ∀ h, (fun v => (fixedPairGale B (normalizedSeedGale341 Z)*g) (h,v) ()) ∈
      Support131 B f) :
    ∃ (d e q : K[X]) (R : Matrix W (H ⊕ W) K[X]) (T : Matrix V W K[X])
      (N : Matrix ((i : H ⊕ W) × D i) Unit K[X]),
      d.eval 0=1 ∧ e.eval 0=1 ∧ q.eval 0≠0 ∧ atParam N 0=f ∧
      pCoeff 1 N=d.coeff 1 • f+g ∧ atParam T 0=C₀ ∧ atParam R 0=Z ∧
      ∀ t : K, q.eval t≠0 → d.eval t≠0 ∧ e.eval t≠0 ∧
        let F := pairValues B ((d.eval t)⁻¹ • atParam N t)
        let Zt := (e.eval t)⁻¹ • atParam R t
        let Ct := (d.eval t)⁻¹ • atParam T t
        Ct*Zt=F ∧ Ct*(Z.submatrix _root_.id Sum.inr)=F.submatrix _root_.id Sum.inr := by
  classical
  let Γ := normalizedSeedGale341 Z
  let S := Z.submatrix _root_.id Sum.inr
  let U : Matrix (H ⊕ W) (H ⊕ W) K := Matrix.fromBlocks
    (1 : Matrix H H K) 0 (Γ.submatrix _root_.id Sum.inr).transpose 1
  have hU : IsUnit U.det := by simp [U,Matrix.det_fromBlocks_zero₁₂]
  obtain ⟨hp,hRank,_,hZ⟩ := normalized_seed_gale341 Z hS
  have hKer : fixedPairGale B Γ * f = 0 := by
    have hF : pairValues B f * Γ.transpose=0 := by
      rw [hf,(descended_seed_gale341 Z C₀ hS).1]
    apply Matrix.ext
    rintro ⟨i,p⟩ ⟨⟩
    rw [fixedPairGale_row]
    have hh := congrFun (congrFun hF p) i
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pairValues,Matrix.of_apply,Matrix.zero_apply,mul_comm]
      using hh
  obtain ⟨d,e,q,R,T,N,hd,he,hq,hN,hN1,hT,hR,hArc⟩ :=
    actual_fixed_pair_physical_arc320 B Γ f g hp hRank hMax hKer hg
  have hT' : atParam T 0=C₀*S := by
    rw [hT,hf]
    exact (descended_seed_gale341 Z C₀ hS).2
  obtain ⟨hR0,hT0⟩ := restored_third_seed321 U _ (atParam R 0) (atParam T 0)
    Z C₀ S hU hS hR hZ hT'
  let R' := S.map Polynomial.C * R
  let T' := T * S⁻¹.map Polynomial.C
  have hRp (t : K) : atParam R' t = S * atParam R t := by
    rw [show R'=S.map Polynomial.C*R from rfl,atParam_mul,atParam_const]
  have hTp (t : K) : atParam T' t = atParam T t*S⁻¹ := by
    rw [show T'=T*S⁻¹.map Polynomial.C from rfl,atParam_mul,atParam_const]
  refine ⟨d,e,q,R',T',N,hd,he,hq,hN,hN1,(hTp 0).trans hT0,
    (hRp 0).trans hR0,fun t ht => ?_⟩
  obtain ⟨hdt,het,hProd,hRead⟩ := hArc t ht
  refine ⟨hdt,het,?_⟩
  dsimp only
  rw [hRp,hTp]
  have hRT : ((e.eval t)⁻¹ • (S * atParam R t))=S*((e.eval t)⁻¹ • atParam R t) := by
    rw [Matrix.mul_smul]
  have hTT : ((d.eval t)⁻¹ • (atParam T t*S⁻¹))=((d.eval t)⁻¹ • atParam T t)*S⁻¹ := by
    rw [Matrix.smul_mul]
  rw [hRT,hTT]
  constructor
  · rw [restored_third_word321 _ _ S hS]
    exact hProd
  · change ((d.eval t)⁻¹ • atParam T t)*S⁻¹*S= _
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hS,Matrix.mul_one]
    exact hRead

#print axioms actual_gale_arc_restores_seed347
end
end RectangularH3.Projective.MotionLift
