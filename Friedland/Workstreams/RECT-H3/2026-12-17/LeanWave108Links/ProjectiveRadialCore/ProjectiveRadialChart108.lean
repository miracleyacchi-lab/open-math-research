import ProjectiveDominant
/-! A polynomial chart for dividing by the actual selected radial images.
The determinant chart is needed only as one nonempty open. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false

variable {R K H V W T : Type*} [CommRing R] [Field K]
  [Fintype H] [Fintype V] [Fintype W] [DecidableEq W]

/-- Complete the marked columns by fixed coordinate vectors. -/
def radialFrame (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → R) : Matrix W W R :=
  of fun w i => (e.symm i).elim (fun h => y (w,m h))
    (fun v => if w = e (.inr v) then 1 else 0)

def radialProjection (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → R) : Matrix V W R :=
  (radialFrame m e y).adjugate.submatrix (fun v => e (.inr v)) id

def radialRecord (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → R) :
    Matrix V (Retained m) R :=
  radialProjection m e y * of (fun w t => y (w,t.val))

def headExtend (e : H ⊕ V ≃ W) (u : H → R) : W → R :=
  fun w => (e.symm w).elim u (fun _ => 0)

def tailExtend (e : H ⊕ V ≃ W) (u : V → R) : W → R :=
  fun w => (e.symm w).elim (fun _ => 0) u

def selectedImages (m : H ↪ T) (y : W × T → R) : Matrix W H R :=
  of fun w h => y (w,m h)

theorem frame_on_head (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → R) (u : H → R) :
    radialFrame m e y *ᵥ headExtend e u = selectedImages m y *ᵥ u := by
  classical
  funext w
  rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum]
  rw [← e.sum_comp]
  simp [radialFrame,headExtend,selectedImages,Fintype.sum_sum_type]

theorem projection_on_frame (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → R) (u : W → R) (i : V) :
    (radialProjection m e y *ᵥ (radialFrame m e y *ᵥ u)) i =
      (radialFrame m e y).det * u (e (.inr i)) := by
  have h : radialProjection m e y *ᵥ (radialFrame m e y *ᵥ u) =
      fun i : V => ((radialFrame m e y).adjugate *ᵥ (radialFrame m e y *ᵥ u)) (e (.inr i)) := by
    funext i
    simp [radialProjection,Matrix.mulVec_apply_eq_sum]
  rw [h,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem radial_projection_onto (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → K)
    (hy : (radialFrame m e y).det ≠ 0) :
    Function.Surjective (radialProjection m e y).mulVec := by
  intro z
  refine ⟨radialFrame m e y *ᵥ tailExtend e (fun i => (radialFrame m e y).det⁻¹ * z i),?_⟩
  funext i
  rw [projection_on_frame]
  simp [tailExtend,hy]

/-- The kernel is exactly the image of the selected columns and not a
possibly larger space. -/
theorem radial_projection_exact (m : H ↪ T) (e : H ⊕ V ≃ W) (y : W × T → K)
    (hy : (radialFrame m e y).det ≠ 0) (z : W → K) :
    radialProjection m e y *ᵥ z = 0 ↔ ∃ u, selectedImages m y *ᵥ u = z := by
  constructor
  · intro hz
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy))
    obtain ⟨v,hv⟩ := hs z
    have hv' : radialFrame m e y *ᵥ v = z := hv
    have hz' i : v (e (.inr i)) = 0 := by
      have h := congrFun hz i
      rw [← hv',projection_on_frame] at h
      exact (mul_eq_zero.mp h).resolve_left hy
    refine ⟨fun h => v (e (.inl h)),?_⟩
    have he : headExtend (R:=K) e (fun h => v (e (.inl h))) = v := by
      funext i
      obtain ⟨r,rfl⟩ := e.surjective i
      cases r with
      | inl h => simp [headExtend]
      | inr i => simpa [headExtend] using (hz' i).symm
    rw [← frame_on_head m e y,he,hv']
  · rintro ⟨u,rfl⟩
    rw [← frame_on_head m e y]
    funext i
    rw [projection_on_frame]
    simp [headExtend]

#print axioms radial_projection_onto
#print axioms radial_projection_exact
end
end RectangularH3.Projective
