import SeamMarkedLift152
import SeamCauchy152
import SeamAmbient152

/-! Exact one-receiver PAPER_PIN bridge for NINE_TWENTYFOUR §4.
It works with genuine physical primary projections, not independent
abstract subspace dimensions. The remaining full tangent row-chart
witness is not assumed or asserted by this module. -/
namespace RectangularH3.SmallWide.Deficient152
open LinearMap Submodule Module
noncomputable section

/-- If the entire label space has adequate capacity, realize the given
possibly deficient core map in a new physical secondary owner. The
owner is transverse except for the prescribed, actual full-target mark. -/
theorem realize_deficient_core_in_actual_owner
    {F C W B V : Type*} [Field F]
    [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] [AddCommGroup V] [Module F V]
    [FiniteDimensional F C] [FiniteDimensional F B] [FiniteDimensional F V]
    (U : Submodule F B) (P : B →ₗ[F] V) (Yc : C →ₗ[F] V)
    (J : W →ₗ[F] C) (φ : W →ₗ[F] U)
    {k : ℕ} (hPU : Function.Surjective (P.comp U.subtype))
    (hYJ : Function.Injective (Yc.comp J))
    (hφ : (P.comp U.subtype).comp φ = Yc.comp J)
    (hcapacity : finrank F V ≤ finrank F (range Yc)+k)
    (hd : finrank F ((C × (Fin k → F)) ⧸ range ((inl F C (Fin k → F)).comp J)) =
        finrank F (B ⧸ U)) :
    ∃ Ψ : C × (Fin k → F) →ₗ[F] B, Function.Injective Ψ ∧
      Function.Surjective (P.comp Ψ) ∧
      (P.comp Ψ).comp (inl F C (Fin k → F)) = Yc ∧
      Ψ.comp ((inl F C (Fin k → F)).comp J) = U.subtype.comp φ ∧
      ker (U.mkQ.comp Ψ) = range ((inl F C (Fin k → F)).comp J) := by
  obtain ⟨Y,hY,hcore⟩ := complete_deficient_core Yc hcapacity
  let I := inl F C (Fin k → F)
  have hh : Y.comp (I.comp J) = Yc.comp J := by
    rw [← comp_assoc]
    exact congrArg (fun X : C →ₗ[F] V => X.comp J) hcore
  let Ξ := I.comp J
  have hi : Function.Injective (Y.comp Ξ) := by change Function.Injective (Y.comp (I.comp J)); rw [hh]; exact hYJ
  have hφ' : (P.comp U.subtype).comp φ = Y.comp Ξ := by rw [show Ξ = I.comp J from rfl,hh]; exact hφ
  obtain ⟨Ψ,hInj,hProj,hMarked,hKer⟩ := ambient_secondary_owner U P Y Ξ φ hPU hi hφ' hd
  exact ⟨Ψ,hInj,by rw [hProj]; exact hY,by rw [hProj]; exact hcore,hMarked,hKer⟩

#print axioms realize_deficient_core_in_actual_owner
end
end RectangularH3.SmallWide.Deficient152
