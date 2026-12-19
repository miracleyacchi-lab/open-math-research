import CoreFanFullStationarySaturation368
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

theorem actual_contact_stationary370 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) :
    let m := literalMarkOf294 (x ∘ e)
    let T := slices293 (fun p => eval x (f p))
    extendedContact308 e f x = stationaryRadials368 m ⊔ stationaryContactSum368 m T := by
  dsimp only
  let u := x ∘ e
  let m := literalMarkOf294 u
  let g : Fiber293 a b c → ℂ := fun p => eval x (f p)
  let T := slices293 g
  let F : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ := fun p => C (g p)
  have hU : literalMarkPack294 m = u := by
    funext ⟨i,s⟩
    rcases s with s | (s|s) <;> rfl
  have hX (i : Fin r) : literalPairMatrix362 m i = (pairPoly300 i).map (eval u) := by
    rw [literalPairMatrix362,hU]
  have hH (i : Fin r) : literalHessMatrix362 m T i = (hessianPoly300 i F).map (eval u) := by
    rw [literalHessMatrix362,hU]
    rfl
  have hD (i : Fin r) : (contactTests300 i F).map (eval u) =
      T.transpose * literalPairMatrix362 m i := by
    rw [contactTests300,Matrix.map_mul,hX]
    congr 1
    ext j p
    simp [T,slices293,F]
  have hDj (i : Fin r) (v : PairArm300 a b → ℂ) :
      literalBorderFirst365 m T i v = 0 ↔ (contactTests300 i F).map (eval u) *ᵥ v = 0 := by
    rw [hD, ← Matrix.mulVec_mulVec]
    change (dotProductEquiv ℂ (Fin c)) (_ *ᵥ (_ *ᵥ v)) = 0 ↔ _ *ᵥ (_ *ᵥ v) = 0
    rw [← (dotProductEquiv ℂ (Fin c)).map_zero]
    exact (dotProductEquiv ℂ (Fin c)).injective.eq_iff
  change actualContactSum302 F u = stationaryRadials368 m ⊔ stationaryContactSum368 m T
  apply le_antisymm
  · unfold actualContactSum302
    apply sup_le
    · apply iSup_le
      intro i
      rintro _ ⟨p,hp,rfl⟩
      let v := p ∘ Sum.inl
      let z := p ∘ Sum.inr
      let D := (contactTests300 i F).map (eval u)
      have hb : (literalBorder300 i F).map (eval u) *ᵥ p = 0 := LinearMap.mem_ker.mp hp
      have hd : D *ᵥ v = 0 := by
        funext j
        have h := congrFun hb (.inl j)
        rw [literal_border_eval300,Matrix.fromBlocks_mulVec] at h
        simpa [D,v] using h
      have hh : (literalHessMatrix362 m T i *ᵥ v) = D.transpose *ᵥ z := by
        funext j
        have h := congrFun hb (.inr j)
        rw [literal_border_eval300,Matrix.fromBlocks_mulVec] at h
        have h' : (literalHessMatrix362 m T i *ᵥ v) j +
            -(D.transpose *ᵥ z) j = 0 := by
          simpa [hH,D,v,z,Matrix.neg_mulVec] using h
        exact (add_eq_zero_iff_eq_neg.mp h').trans (neg_neg _)
      have ht : ((contactImagePoly300 i).map (eval u)).mulVecLin p =
          (literalPairMatrix362 m i).mulVecLin v := by
        funext j
        change ((contactImagePoly300 i).map (eval u) *ᵥ p) j = (literalPairMatrix362 m i *ᵥ v) j
        rw [contact_image_eval300,hX,pair_tangent_eval300]
        rfl
      rw [ht]
      apply Submodule.mem_sup_right
      apply (le_iSup (fun j => contactImage132 (literalBorderFirst365 m T j)
        (literalBorderHess365 m T j) (literalPairMatrix362 m j).mulVecLin) i)
      obtain ⟨w,hw⟩ := (border_radical132 (literalBorderFirst365 m T i)
        (literalBorderHess365 m T i) v).mpr
        ⟨(hDj i v).mpr hd,fun q hq => by
          change (literalHessMatrix362 m T i *ᵥ v) ⬝ᵥ q = 0
          have hq' := (hDj i q).mp hq
          rw [hh,dotProduct_comm,dotProduct_transpose_mulVec]
          change z ⬝ᵥ (D *ᵥ q) = 0
          rw [hq',dotProduct_zero]⟩
      exact ⟨(v,w),hw,rfl⟩
    · exact le_sup_left
  · apply sup_le
    · exact le_sup_right
    · apply iSup_le
      intro i
      rintro _ ⟨⟨v,w⟩,hp,rfl⟩
      have h := (border_radical132 (literalBorderFirst365 m T i)
        (literalBorderHess365 m T i) v).mp ⟨w,hp⟩
      change (literalPairMatrix362 m i *ᵥ v) ∈ actualContactSum302 F u
      rw [hX]
      apply actual_border_radical_mem340 i u F v ((hDj i v).mp h.1)
      intro q hq
      rw [← hH]
      exact h.2 q ((hDj i q).mpr hq)

#print axioms actual_contact_stationary370
end
end RectangularH3.FortyEight.SmallWide
