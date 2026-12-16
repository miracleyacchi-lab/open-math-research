import FortyEightOutside25
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A certificate in ordinary annihilator coordinates. If S is the kernel
    of F, differentiating membership F(t)u(t)=0 gives -F'(0)u=F(0)u'.
    No arbitrary extension of the differential off S is required. -/
namespace RectangularH3.FortyEight
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {b N p : ℕ}

/-- A first-order certificate needs only the equations of the fixed
    selected radials and tangent sections, and the literal second-factor
    radial velocity on the outside set. The lift y may vary with l. -/
theorem outside_motion_of_equations (Q S : Submodule K (Fin b → V))
    (T : Fin p → Submodule K (Fin b → V)) (X : Fin p → Fin b → V)
    (R : Fin N → Fin b → V) (x : Fin N → V)
    (F : (Fin b → V) →ₗ[K] W) (hs : S = LinearMap.ker F)
    (hj : ∀ (i : Fin N) (j : Fin b), ∃ B : (Fin b → V) →ₗ[K] W,
      Q ≤ LinearMap.ker B ∧
      (∀ u, B (R u) = if u = i then F (Pi.single j (x i)) else 0) ∧
      ∀ l, ∃ y ∈ T l, B (X l) = F y) :
    OutsideMotion Q S T X R x := by
  let g := S.liftQ F hs.le
  have hg : LinearMap.ker g = ⊥ := Submodule.ker_liftQ_eq_bot' S F hs
  have hi (v : Fin b → V) : g.leftInverse (F v) = S.mkQ v :=
    LinearMap.leftInverse_apply_of_inj hg (S.mkQ v)
  intro i j
  obtain ⟨B,hQ,hR,hX⟩ := hj i j
  refine ⟨g.leftInverse.comp B, ?_, ?_, ?_⟩
  · intro v hv
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp (hQ hv),map_zero])
  · intro u
    rw [LinearMap.comp_apply,hR]
    split <;> first | exact hi _ | exact map_zero _
  · intro l
    obtain ⟨y,hy,he⟩ := hX l
    exact Submodule.mem_map.mpr ⟨y,hy,by rw [LinearMap.comp_apply,he,hi]⟩

#print axioms outside_motion_of_equations
end RectangularH3.FortyEight
