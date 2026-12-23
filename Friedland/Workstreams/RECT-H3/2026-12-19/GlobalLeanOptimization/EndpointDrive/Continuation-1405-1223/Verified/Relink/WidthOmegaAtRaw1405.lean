import WidthOmegaActual1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial

/-- The omega map is constructed on a supplied shared raw rank witness,
not by selecting another old Y configuration. -/
theorem omega_at_raw1405 {E A B C P H : Type}
    [Fintype B] [Fintype P] [Fintype H] (e : E) (f : P→E) (g : H→E)
    (v : WidthRaw E A B C→ℂ)
    (hD' : Function.Surjective ((oldYPoly1302 (Sum.elim f g)).map (eval v)).mulVec)
    (hF' : Function.Injective ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec)
    (hG' : Function.Injective ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g)).map (eval v)).mulVec) :
    ∃ ω : B→ℂ,∃ u : Unit⊕P→ℂ,∃ w : H→ℂ,
      ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec u=ω ∧
      ((oldYPoly1302 g).map (eval v)).mulVec w=ω ∧ u (.inl ())=1 ∧
      (∀ u', ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec u'=ω → u'=u) ∧
      (∀ w', ((oldYPoly1302 g).map (eval v)).mulVec w'≠fun i=>v (.inl (e,i))) := by
  let F : Matrix B P ℂ := (oldYPoly1302 f).map (eval v)
  let G : Matrix B H ℂ := (oldYPoly1302 g).map (eval v)
  have hMatD : (oldYPoly1302 (Sum.elim f g)).map (eval v)=Matrix.fromCols F G := by
    ext i (j|j) <;> rfl
  have hMatF : (oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)=
      Matrix.fromCols (Matrix.of (fun i (_:Unit)=>v (.inl (e,i)))) F := by
    ext i (j|j)
    · simp [oldYPoly1302,Matrix.map_apply,Matrix.fromCols_apply_inl]
    · rfl
  have hMatG : (oldYPoly1302 (Sum.elim (fun _ : Unit=>e) g)).map (eval v)=
      Matrix.fromCols (Matrix.of (fun i (_:Unit)=>v (.inl (e,i)))) G := by
    ext i (j|j)
    · simp [oldYPoly1302,Matrix.map_apply,Matrix.fromCols_apply_inl]
    · rfl
  rw [hMatD] at hD'
  rw [hMatF] at hF'
  rw [hMatG] at hG'
  obtain ⟨ω,u,w,hU,hW,hu,uniq,nlo⟩:=omega_from_real_banks1302 _ F G hD' hF' hG'
  exact ⟨ω,u,w,by rwa [hMatF],hW,hu,fun u' h=>uniq u' (by rwa [hMatF] at h),nlo⟩


#print axioms omega_at_raw1405
end RectangularH3.WidthStep
