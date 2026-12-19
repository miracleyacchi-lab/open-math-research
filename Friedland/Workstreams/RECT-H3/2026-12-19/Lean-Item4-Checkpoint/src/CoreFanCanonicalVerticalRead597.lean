import CoreFanActualFlagSections593
import CoreFanVerticalQuotientFlag581

namespace RectangularH3.Projective.MotionLift
open LinearMap Module
noncomputable section

/-- Read the genuine vertical motion in the physical quotient from a
pointwise section derivative. No common linear choice of sections is
imposed. The exact border residual makes the two quotient classes equal. -/
theorem canonical_vertical_read597 {A F V Y U : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup U] [Module ℂ U]
    (border : A →ₗ[ℂ] F) (X : A →ₗ[ℂ] V) (dA : U →ₗ[ℂ] (A →ₗ[ℂ] F))
    (M : V →ₗ[ℂ] Y) (W : Submodule ℂ (Module.Dual ℂ V))
    (hM : Function.Surjective M)
    (hW : W=(ker M).dualAnnihilator)
    (Z : Submodule ℂ (Module.Dual ℂ V))
    (Q : Z →ₗ[ℂ] Module.Dual ℂ F)
    (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Module.Dual ℂ V ⧸ Z)))
    (hRead : ∀ u z (z' : Module.Dual ℂ V),
      (∀ v ∈ ker border, z' (X v)=Q z (dA u v)) → dZ u z=Z.mkQ z') :
    let N := Z.comap W.subtype
    let j : (W ⧸ N) →ₗ[ℂ] Module.Dual ℂ V ⧸ Z := N.mapQ Z W.subtype le_rfl
    ∃ (q : Module.Dual ℂ Y ≃ₗ[ℂ] W),
      (∀ l, (q l).val=M.dualMap l) ∧
      ∀ (d' : U →ₗ[ℂ] (Z →ₗ[ℂ] W ⧸ N)), (∀ u z, j (d' u z)=dZ u z) →
      ∀ u z (dl : Module.Dual ℂ Y),
        (∀ v ∈ ker border, dl (M (X v))=Q z (dA u v)) →
        d' u z=N.mkQ (q dl) := by
  dsimp only
  subst W
  -- Use the fixed radial quotient directly; its covectors are written
  -- by their actual values on M, not by an independently chosen chart.
  obtain ⟨e,he⟩ := RectangularH3.FortyEight.SmallWide.vertical_quotient_covector581 M (ker M) hM rfl
  let W := (ker M).dualAnnihilator
  let N := Z.comap W.subtype
  let j : (W ⧸ N) →ₗ[ℂ] Module.Dual ℂ V ⧸ Z := N.mapQ Z W.subtype le_rfl
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    change ker (N.mapQ Z W.subtype le_rfl)=⊥
    rw [Submodule.ker_mapQ]
    apply le_antisymm _ bot_le
    rw [Submodule.map_le_iff_le_comap]
    exact (Submodule.ker_mkQ N).symm.le
  have he' (l : Module.Dual ℂ Y) : (e l).val=M.dualMap l :=
    LinearMap.ext (he l)
  refine ⟨e,he',fun d' hd u z dl hr => ?_⟩
  apply hj
  rw [hd]
  change dZ u z=Z.mkQ (e dl).val
  apply hRead u z
  intro v hv
  rw [he dl]
  exact hr v hv

#print axioms canonical_vertical_read597
end
end RectangularH3.Projective.MotionLift
