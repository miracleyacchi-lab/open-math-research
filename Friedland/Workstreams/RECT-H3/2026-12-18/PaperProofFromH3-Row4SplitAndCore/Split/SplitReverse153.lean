import SixOneCommonSurj140
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Projection

namespace RectangularH3.SmallWide.SplitReverse153

open Matrix MvPolynomial
open scoped Matrix
noncomputable section

/-- A receiver projection can be varied arbitrarily while fixing the actual
successor projection. The change in the owner's columns lies in the already
fixed successor subspace, so its kernel and the coefficient lists do not change. -/
theorem vary_owner_projection
    {F X M T V : Type*} [Field F]
    [AddCommGroup X] [Module F X] [AddCommGroup M] [Module F M]
    [AddCommGroup T] [Module F T] [AddCommGroup V] [Module F V]
    (U : Submodule F M) (A : M →ₗ[F] T) (B : M →ₗ[F] V)
    (hA : A.comp U.subtype = 0) (hB : Function.Surjective (B.comp U.subtype))
    (Y₀ : X →ₗ[F] M) (D : X →ₗ[F] V) :
    ∃ Y : X →ₗ[F] M, A.comp Y = A.comp Y₀ ∧
      B.comp Y = D ∧ ∀ x, Y x - Y₀ x ∈ U := by
  obtain ⟨s,hs⟩ := (B.comp U.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hB)
  let correction := U.subtype.comp (s.comp (D-B.comp Y₀))
  refine ⟨Y₀+correction,?_,?_,?_⟩
  · ext x
    have z := DFunLike.congr_fun hA (s ((D-B.comp Y₀) x))
    change A (Y₀ x + (s ((D-B.comp Y₀) x) : M)) = A (Y₀ x)
    rw [map_add]
    change A (s ((D-B.comp Y₀) x) : M)=0 at z
    rw [z,add_zero]
  · ext x
    have z := DFunLike.congr_fun hs ((D-B.comp Y₀) x)
    change B (s ((D-B.comp Y₀) x) : M) = D x-B (Y₀ x) at z
    change B (Y₀ x + (s ((D-B.comp Y₀) x) : M)) = D x
    rw [map_add,z,add_sub_cancel]
  · intro x
    change Y₀ x + (s ((D-B.comp Y₀) x) : M)-Y₀ x ∈ U
    rw [add_sub_cancel_left]
    exact (s ((D-B.comp Y₀) x)).property

/-- One slot's compressed quotient can send its independent coefficient list
to any template; in particular it can send it to the coordinate basis. -/
theorem one_slot_iso {F K I J : Type*} [Field F] [Fintype K] [Fintype I] [Fintype J] [DecidableEq J]
    (R : Matrix J K F) (C : Matrix I J F)
    (hR : Function.Surjective R.mulVec) (hC : Function.Injective C.mulVec) :
    ∃ D : Matrix K I F, R*D*C = 1 := by
  classical
  obtain ⟨l,hl⟩ := C.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hC)
  obtain ⟨s,hs⟩ := R.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hR)
  let D := LinearMap.toMatrix' (s.comp l)
  refine ⟨D, ?_⟩
  apply Matrix.toLin'.injective
  change (R*D*C).mulVecLin = (1 : Matrix J J F).mulVecLin
  apply LinearMap.ext
  intro x
  have hl' : l (C.mulVec x) = x := DFunLike.congr_fun hl x
  have hs' : R.mulVec (s x) = x := DFunLike.congr_fun hs x
  change (R*D*C).mulVec x = (1 : Matrix J J F).mulVec x
  rw [← Matrix.mulVec_mulVec x (R*D) C, ← Matrix.mulVec_mulVec (C.mulVec x) R D]
  rw [show D.mulVec (C.mulVec x) = s (l (C.mulVec x)) by exact LinearMap.toMatrix'_mulVec _ _,hl',hs',
    Matrix.one_mulVec]

/-- Simultaneously hit the required ranks of all slots using one projected
owner matrix. Extra rank tests represented by a nonzero polynomial survive. -/
theorem common_slots {F K I G : Type*} [Field F] [Infinite F]
    [Fintype K] [Fintype I] [Fintype G] {J : G → Type*} [∀ g,Fintype (J g)]
    (R : ∀ g, Matrix (J g) K F) (C₀ : ∀ g, Matrix I (J g) F)
    (hR : ∀ g,Function.Surjective (R g).mulVec)
    (hC : ∀ g,Function.Injective (C₀ g).mulVec)
    {D₀ : MvPolynomial (K×I) F} (hD₀ : D₀≠0) :
    ∃ z : K×I → F, eval z D₀≠0 ∧
      ∀ g, Function.Injective ((R g)*Matrix.of (fun k i => z (k,i))*C₀ g).mulVec := by
  classical
  let V : Matrix K I (MvPolynomial (K×I) F) := Matrix.of fun k i => X (k,i)
  let A (g : G) := (R g).map (MvPolynomial.C : F →+* MvPolynomial (K×I) F) *
    V * (C₀ g).map (MvPolynomial.C : F →+* MvPolynomial (K×I) F)
  have eqv (g : G) (z : K×I→F) : (A g).map (eval z) =
      (R g)*Matrix.of (fun k i => z (k,i))*C₀ g := by
    unfold A
    rw [Matrix.map_mul,Matrix.map_mul]
    congr 1
    · congr 1 <;> ext i j <;> simp [V]
    · ext i j
      simp
  have hex (g : G) : ∃ z : K×I→F, Function.Surjective ((A g).map (eval z)).mulVec := by
    obtain ⟨D,hD⟩ := one_slot_iso (R g) (C₀ g) (hR g) (hC g)
    refine ⟨fun s => D s.1 s.2, ?_⟩
    rw [eqv]
    change Function.Surjective (R g*D*C₀ g).mulVec
    rw [hD]
    intro x
    exact ⟨x, Matrix.one_mulVec _⟩
  obtain ⟨z,hz,hzz⟩ := RectangularH3.FirstAxes.SixOne.normalized_common_receiver_open A hex hD₀
  refine ⟨z,hz,fun g => ?_⟩
  have h := hzz g
  rw [eqv] at h
  classical
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp h)

#print axioms vary_owner_projection
#print axioms one_slot_iso
#print axioms common_slots
end
end RectangularH3.SmallWide.SplitReverse153
