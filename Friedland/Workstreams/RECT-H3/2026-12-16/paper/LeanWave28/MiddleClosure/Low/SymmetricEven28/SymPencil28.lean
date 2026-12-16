import ContactColumns

/-! Nonzero specialization for an *augmented* linear pencil.
Only the source needs a finite coordinate injection. The row type can
include all argument vectors of the genuine tangent equations. -/
namespace RectangularH3.OneSided.Many.Symmetric
open MvPolynomial
open scoped Matrix
noncomputable section
variable {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem pencil_identity (D : (I → ℂ) →ₗ[ℂ] (I → ℂ)) :
    ∃ z : ℂ, z≠0 ∧ ∀ x, x+z • D x=0 → x=0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let B := LinearMap.toMatrix' D
  let L : Matrix I I (MvPolynomial Unit ℂ) := Matrix.of fun i j =>
    C ((1 : Matrix I I ℂ) i j) + X () * C (B i j)
  have evalL (u : Unit → ℂ) : L.map (eval u) = 1 + u () • B := by
    ext i j
    simp [L,Matrix.map_apply]
  have hM : ∃ u, Function.Injective (L.map (eval u)).mulVec := by
    refine ⟨0,?_⟩
    rw [evalL,Pi.zero_apply,zero_smul,add_zero]
    intro x y h
    simpa only [Matrix.one_mulVec] using h
  have hZ : Contact.Generic (fun u : Unit → ℂ => u ()≠0) := by
    refine ⟨X (),X_ne_zero _,?_⟩
    intro u h;simpa using h
  obtain ⟨u,hu,hL⟩ := (hZ.and (Contact.generic_injective L hM)).nonempty
  refine ⟨u (),hu,?_⟩
  intro x hx
  apply hL
  rw [Matrix.mulVec_zero,evalL,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
      show B.mulVec x=D x from LinearMap.toMatrix'_mulVec D x,hx]

theorem pencil (e : V →ₗ[ℂ] (I → ℂ)) (he : Function.Injective e)
    (f g : V →ₗ[ℂ] W) (hf : ∀ x, f x=0 → x=0) :
    ∃ z : ℂ, z≠0 ∧ ∀ x, f x+z • g x=0 → x=0 := by
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    exact hf _ (by rw [map_sub,h,sub_self])
  obtain ⟨h,hh⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨a,ha⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let D := e.comp (h.comp (g.comp a))
  obtain ⟨z,hz,hD⟩ := pencil_identity D
  refine ⟨z,hz,?_⟩
  intro x h0
  have hax : a (e x)=x := DFunLike.congr_fun ha x
  have hhx : h (f x)=x := DFunLike.congr_fun hh x
  apply he
  rw [map_zero]
  apply hD
  have heq := congrArg (fun t => e (h t)) h0
  simpa only [D,LinearMap.comp_apply,hax,map_add,map_smul,map_zero,hhx] using heq

#print axioms pencil_identity
#print axioms pencil
end
end RectangularH3.OneSided.Many.Symmetric
