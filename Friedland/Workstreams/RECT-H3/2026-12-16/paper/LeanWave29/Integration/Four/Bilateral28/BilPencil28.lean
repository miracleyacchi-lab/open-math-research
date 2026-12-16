import SymPencil28

/-! A single symmetrising perturbation for two oppositely oriented
systems. Only one orientation need be initially injective. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open MvPolynomial
variable {I W : Type*} [Fintype I] [DecidableEq I] [AddCommGroup W] [Module ℂ W]

theorem pencil_open (F G : (I → ℂ) →ₗ[ℂ] (I → ℂ))
    (w : ℂ) (hw : ∀ v, F v+w • G v=0 → v=0) :
    Contact.Generic (fun x : Unit → ℂ => ∀ v, F v+x () • G v=0 → v=0) := by
  let M : Matrix I I (MvPolynomial Unit ℂ) := Matrix.of fun i j =>
    C (LinearMap.toMatrix' F i j)+X () * C (LinearMap.toMatrix' G i j)
  have he (x : Unit → ℂ) (v : I → ℂ) :
      (M.map (eval x)).mulVec v = F v+x () • G v := by
    have ha : M.map (eval x) = LinearMap.toMatrix' F+x () • LinearMap.toMatrix' G := by
      ext i j
      simp [M,Matrix.map_apply]
    rw [ha,Matrix.add_mulVec,Matrix.smul_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  have hi : Function.Injective (M.map (eval (fun _ => w))).mulVec := by
    intro v u hu
    apply sub_eq_zero.mp
    apply hw
    rw [←he (fun _ => w),Matrix.mulVec_sub,hu,sub_self]
  refine (Contact.generic_injective M ⟨_,hi⟩).mono ?_
  intro x hx v hv
  apply hx
  rw [Matrix.mulVec_zero,he,hv]

theorem reverse_pencil (F G : (I → ℂ) →ₗ[ℂ] W) (hf : ∀ v, F v=0 → v=0) :
    ∃ z : ℂ, (∀ v, F v+z • G v=0 → v=0) ∧ (∀ v, G v+z • F v=0 → v=0) := by
  have hi : Function.Injective F := by
    intro v u hu
    apply sub_eq_zero.mp
    exact hf _ (by rw [map_sub,hu,sub_self])
  obtain ⟨h,hh⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hF (v) : h (F v)=v := DFunLike.congr_fun hh v
  let D := h.comp G
  let E := LinearMap.id (R:=ℂ) (M:=I → ℂ)
  obtain ⟨w,hw,hg⟩ := OneSided.Many.Symmetric.pencil_identity D
  have h₀ := pencil_open E D w hg
  have h₁ := pencil_open D E w⁻¹ (by
    intro v hv
    apply hg
    have hz := congrArg (w • ·) hv
    rw [smul_add,smul_inv_smul₀ hw,smul_zero,add_comm] at hz
    exact hz)
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,ha,hb⟩ := (h₀.and h₁).nonempty
  refine ⟨x (),fun v hv => ha v ?_,fun v hv => hb v ?_⟩
  · have hu := congrArg h hv
    rw [map_add,hF,map_smul,map_zero] at hu
    exact hu
  · have hu := congrArg h hv
    rw [map_add,map_smul,hF,map_zero] at hu
    exact hu

#print axioms reverse_pencil
end
end RectangularH3.Four.Bins.Shape.Opposite
