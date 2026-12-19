import CoreFanWeightedBorderRadial429
import CoreFanWeightedGaugeLift427
import CoreFanWeightedActualProjection428

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def fanWeightedLocalImage430 (z : Arm293 a b c r → ℂ) (i : Fin r) :
    (Col302 a b c → ℂ) →ₗ[ℂ] ((Fin a × Fin b → ℂ) ⧸ rawRadialSpan313 z) :=
  (rawRadialSpan313 z).mkQ.comp ((contactImagePoly300 i).map (eval z)).mulVecLin

theorem fan_weighted_canonical_gauge430
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (i : Fin r)
    (hf : literalJac293 (literalMarkOf294 (z ∘ e))*ᵥ(fun p => eval z (f p))=0)
    (p : Fin a) (q : Fin b)
    (hp : (literalMarkOf294 (z ∘ e)).x i p≠0)
    (hq : (literalMarkOf294 (z ∘ e)).y i q≠0) :
    let B := ker ((extendedBorder308 e f i).map (eval z)).mulVecLin
    let F := (fanWeightedLocalImage430 (z ∘ e) i).domRestrict B
    let D := range F
    ∃ W : D →ₗ[ℂ] B,
      ∀ d : D, F (W d)=d.val ∧ (W d).val (.inl (.inl p))=0 ∧ (W d).val (.inl (.inr q))=0 := by
  classical
  dsimp only
  let m := literalMarkOf294 (z ∘ e)
  let B := ker ((extendedBorder308 e f i).map (eval z)).mulVecLin
  let F := (fanWeightedLocalImage430 (z ∘ e) i).domRestrict B
  let D := range F
  let f' : B →ₗ[ℂ] D := F.codRestrict D (fun w => ⟨w,rfl⟩)
  let U : B →ₗ[ℂ] (Fin a → ℂ) :=
    { toFun := fun w j => w.val (.inl (.inl j)), map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  let V : B →ₗ[ℂ] (Fin b → ℂ) :=
    { toFun := fun w j => w.val (.inl (.inr j)), map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  let gx := (m.x i p)⁻¹ • LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin a => ℂ) p
  let gy := (m.y i q)⁻¹ • LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin b => ℂ) q
  obtain ⟨hx,hy⟩ := fan_weighted_border_radials429 e f z i hf
  let bx : B := ⟨fanWeightedFirstRadial429 m i,mem_ker.mpr hx⟩
  let by' : B := ⟨fanWeightedSecondRadial429 m i,mem_ker.mpr hy⟩
  have hrad : ∀ w : B,
      ((contactImagePoly300 i).map (eval (z ∘ e)))*ᵥ w.val = literalRadial302 (z ∘ e) i →
      f' w=0 := by
    intro w hw
    apply Subtype.ext
    change (rawRadialSpan313 (z ∘ e)).mkQ
      (((contactImagePoly300 i).map (eval (z ∘ e)))*ᵥ w.val)=0
    rw [hw]
    exact mem_ker.mp (by rw [Submodule.ker_mkQ]; exact Submodule.subset_span ⟨i,rfl⟩)
  have hbX : f' bx=0 := by
    apply hrad
    funext j
    rw [contact_image_eval300]
    simp [bx,fanWeightedFirstRadial429,literalRadial302,m]
  have hbY : f' by'=0 := by
    apply hrad
    funext j
    rw [contact_image_eval300]
    simp [by',fanWeightedSecondRadial429,literalRadial302,m]
  have hPair (w : B) (hu : U w=0) (hv : V w=0) : f' w=0 := by
    apply Subtype.ext
    change (rawRadialSpan313 (z ∘ e)).mkQ
      (((contactImagePoly300 i).map (eval (z ∘ e)))*ᵥ w.val)=0
    have hzero : ((contactImagePoly300 i).map (eval (z ∘ e)))*ᵥ w.val=0 := by
      funext j
      rw [contact_image_eval300]
      change U w j.1 * _ + _ * V w j.2=0
      simp [hu,hv]
    rw [hzero,map_zero]
  obtain ⟨W,hW,hGauge,_⟩ := fan_weighted_gauge_lift427
    f' (by rintro ⟨d,w,rfl⟩; exact ⟨w,rfl⟩) U V gx gy bx by' hbX hbY
    (by simp [gx,U,bx,fanWeightedFirstRadial429,hp,m])
    (by simp [gy,V,by',fanWeightedSecondRadial429,hq,m])
    (by simp [gx,U,by',fanWeightedSecondRadial429])
    (by simp [gy,V,bx,fanWeightedFirstRadial429]) hPair
  refine ⟨W,fun d => ⟨?_,?_,?_⟩⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hW d)
  · have h := (hGauge d).1
    change (m.x i p)⁻¹*(W d).val (.inl (.inl p))=0 at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hp)
  · have h := (hGauge d).2
    change (m.y i q)⁻¹*(W d).val (.inl (.inr q))=0 at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hq)

#print axioms fan_weighted_canonical_gauge430
end
end RectangularH3.FortyEight.SmallWide
