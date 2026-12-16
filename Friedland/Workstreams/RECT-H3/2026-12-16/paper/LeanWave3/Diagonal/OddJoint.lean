import ShortJoint
namespace RectangularH3.ShortJoint
noncomputable section
open MvPolynomial
open scoped BigOperators
theorem simultaneous_dep {S V : Type*} {I J : S → Type*} [Fintype S]
    [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (M : (s : S) → Matrix (I s) (J s) (MvPolynomial V ℂ))
    (h : ∀ s : S, ∃ p : V → ℂ, Function.Surjective ((M s).map (eval p)).mulVec) :
    ∃ p : V → ℂ, ∀ s : S, Function.Surjective ((M s).map (eval p)).mulVec := by
  classical
  choose x hx using h
  have hb (s : S) := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hx s)
  choose B hB using hb
  let det (s : S) := (M s * (B s).map (C : ℂ →+* MvPolynomial V ℂ)).det
  have he (s : S) (p : V → ℂ) :
      eval p (det s) = ((M s).map (eval p) * B s).det := by
    have hc : ((B s).map (C : ℂ →+* MvPolynomial V ℂ)).map (eval p) = B s := by
      ext i j; simp [Matrix.map_apply]
    unfold det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hc]
  have hn (s : S) : det s ≠ 0 := by
    have h1 : eval (x s) (det s) = 1 := by rw [he,hB,Matrix.det_one]
    intro hz
    rw [hz,map_zero] at h1
    exact zero_ne_one h1
  have hp : (∏ s : S, det s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun s _ => hn s)
  obtain ⟨p,hp'⟩ : ∃ p : V → ℂ, eval p (∏ s : S, det s) ≠ 0 := by
    by_contra! hall
    apply hp
    exact MvPolynomial.funext (fun p => by rw [hall p,map_zero])
  rw [map_prod] at hp'
  refine ⟨p,fun s => ?_⟩
  have hdet := Finset.prod_ne_zero_iff.mp hp' s (Finset.mem_univ s)
  rw [he] at hdet
  have hsur : Function.Surjective ((M s).map (eval p) * B s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨(B s).mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩


#print axioms simultaneous_dep
end
end RectangularH3.ShortJoint
