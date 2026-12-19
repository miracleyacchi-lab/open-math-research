import CoreFanFullCanonicalUpper449
import CoreFanActualContactOmission473

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Projective.MotionLift RectangularH3.Contact
noncomputable section

theorem actual_label_contact_eq490 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) :
    let m := literalMarkOf294 (x ∘ e)
    let T := slices293 (fun p => eval x (f p))
    (ker ((extendedBorder308 e f i).map (eval x)).mulVecLin).map
      ((contactImagePoly300 i).map (eval (x ∘ e))).mulVecLin = contactImageLabel449 m T i := by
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
  rw [extendedBorder_eval308]
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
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
    obtain ⟨w,hw⟩ := (border_radical132 (literalBorderFirst365 m T i)
      (literalBorderHess365 m T i) v).mpr
      ⟨(hDj i v).mpr hd,fun q hq => by
        change (literalHessMatrix362 m T i *ᵥ v) ⬝ᵥ q = 0
        have hq' := (hDj i q).mp hq
        rw [hh,dotProduct_comm,dotProduct_transpose_mulVec]
        change z ⬝ᵥ (D *ᵥ q) = 0
        rw [hq',dotProduct_zero]⟩
    exact ⟨(v,w),hw,rfl⟩
  · rintro _ ⟨⟨v,w⟩,hp,rfl⟩
    have h := (border_radical132 (literalBorderFirst365 m T i)
      (literalBorderHess365 m T i) v).mp ⟨w,hp⟩
    have hHess (q : PairArm300 a b → ℂ)
        (hq : (contactTests300 i F).map (eval u) *ᵥ q = 0) :
        ((hessianPoly300 i F).map (eval u) *ᵥ v) ⬝ᵥ q = 0 := by
      rw [← hH]
      exact h.2 q ((hDj i q).mpr hq)
    obtain ⟨z,hz⟩ := contact_transpose_range340 _ _ hHess
    refine ⟨Sum.elim v z, LinearMap.mem_ker.mpr ?_,?_⟩
    · change (literalBorder300 i F).map (eval u) *ᵥ Sum.elim v z = 0
      rw [literal_border_eval300,Matrix.fromBlocks_mulVec]
      funext j
      cases j with
      | inl j => simpa [Function.comp_def] using congrFun ((hDj i v).mp h.1) j
      | inr j => simp [Function.comp_def,Matrix.neg_mulVec,← hz]
    · funext j
      change ((contactImagePoly300 i).map (eval u) *ᵥ Sum.elim v z) j =
        (literalPairMatrix362 m i *ᵥ v) j
      rw [contact_image_eval300,hX,pair_tangent_eval300]
      rfl

#print axioms actual_label_contact_eq490
end
end RectangularH3.FortyEight.SmallWide
