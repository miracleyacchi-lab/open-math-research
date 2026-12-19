import CoreFanMotionSupportCovectorRank550
import CoreFanMixedLiteralKernel371
import CoreFanMotionFullWordSupport551

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

theorem literal_support_fibre_width552 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r)
    (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0) :
    let S := range T.mulVecLin
    let K := seedPairSpace343 m i
    let bas := Module.finBasis ℂ K
    let A := (fixedPairMatrix364 m i).mulVecLin
    finrank ℂ (S.comap ((Matrix.of fun v j => (bas j).val v).mulVecLin)) =
      finrank ℂ S - finrank ℂ (S.map A) ∧
    finrank ℂ ↥(S ⊓ K) = finrank ℂ S - finrank ℂ (S.map A) := by
  classical
  dsimp only
  let S := range T.mulVecLin
  let K := seedPairSpace343 m i
  let bas := Module.finBasis ℂ K
  let A := (fixedPairMatrix364 m i).mulVecLin
  let F := (Matrix.of fun v j => (bas j).val v).mulVecLin
  have hF : F=K.subtype.comp bas.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro w
    funext v
    change (∑ j, (bas j).val v*w j) = (K.subtype (bas.equivFun.symm w)) v
    rw [Basis.equivFun_symm_apply,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hFi : Function.Injective F := by
    rw [hF]
    exact Subtype.val_injective.comp bas.equivFun.symm.injective
  have hFr : range F=K := by
    rw [hF,LinearMap.range_comp,LinearMap.range_eq_top.mpr bas.equivFun.symm.surjective,
      Submodule.map_top,Submodule.range_subtype]
  have hSK : S ⊓ K = S ⊓ ker A := by
    ext v
    change (v∈S ∧ v∈K) ↔ (v∈S ∧ v∈ker A)
    rw [mem_seedPairSpace343,mem_ker]
    have aux : A v=0 ↔ (∀ j, (∑ k, m.y i k*v (j,k))=0) ∧
        (∀ k, (∑ j, m.x i j*v (j,k))=0) := by
      constructor
      · intro h
        exact ⟨fun j => (mixed_pair_left371 m i v j).symm.trans (congrFun h (.inl j)),
          fun k => (mixed_pair_right371 m i v k).symm.trans (congrFun h (.inr k))⟩
      · rintro ⟨hl,hr⟩
        funext p
        change (fixedPairMatrix364 m i *ᵥ v) p=0
        cases p with
        | inl j => rw [mixed_pair_left371]; exact hl j
        | inr k => rw [mixed_pair_right371]; exact hr k
    constructor
    · rintro ⟨hv,hx,hy,_⟩
      exact ⟨hv,aux.mpr ⟨hx,hy⟩⟩
    · rintro ⟨hv,hk⟩
      obtain ⟨u,rfl⟩ := hv
      refine ⟨LinearMap.mem_range_self T.mulVecLin u,(aux.mp hk).1,(aux.mp hk).2,?_⟩
      intro j
      have hrad := (mixed_literal_kernel_iff371 m T).mp hf |>.2 j
      change (∑ p, m.x j p.1*m.y j p.2*(T*ᵥ u) p)=0
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro l _
      have h := congrArg (fun k : ℂ => k*u l) (hrad l)
      simpa only [Finset.sum_mul,zero_mul,mul_assoc] using h
  let P := A.comp S.subtype
  have hPr : range P=S.map A := by rw [show P=A.comp S.subtype from rfl,
    LinearMap.range_comp,Submodule.range_subtype]
  have hPk : (ker P).map S.subtype=S ⊓ ker A := by
    change ((ker A).comap S.subtype).map S.subtype=_
    rw [Submodule.map_comap_subtype,inf_comm]
  have hDim : finrank ℂ (S.comap F)=finrank ℂ ↥(S ⊓ K) := by
    let G := F.domRestrict (S.comap F)
    have hG : Function.Injective G := fun _ _ h => Subtype.ext (hFi h)
    have hGr : range G=S ⊓ K := by
      rw [show G=F.domRestrict (S.comap F) from rfl,
        LinearMap.range_domRestrict,Submodule.map_comap_eq,hFr,inf_comm]
    exact (LinearMap.finrank_range_of_inj hG).symm.trans
      (congrArg (fun q : Submodule ℂ (Fin a × Fin b → ℂ) => finrank ℂ q) hGr)
  have hRank := P.finrank_range_add_finrank_ker
  rw [hPr,← Submodule.finrank_map_subtype_eq S (ker P),hPk] at hRank
  have hD : finrank ℂ ↥(S ⊓ K)=finrank ℂ S-finrank ℂ (S.map A) := by
    rw [hSK]
    omega
  exact ⟨hDim.trans hD,hD⟩

#print axioms literal_support_fibre_width552
end
end RectangularH3.FortyEight.SmallWide
