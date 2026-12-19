import CoreFanPhysicalQuotient345

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- In the low branch, every selected contact contributes the prescribed
number of independent physical cross directions inside one shared record.
Both normalization and dimensions come from the original mark configuration. -/
theorem physical_low_actual_record346 {a b c r k m : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (t : Fin k ↪ Fin r)
    (other : ∀ i : Fin k, Fin (k-1) ≃ {j : Fin k // j ≠ i})
    (d : Fin r → ℕ)
    (F : ∀ i, (Fin b → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))
    (hF : ∀ i, ker (F i) = extendedLow309 e f z i)
    (hOther : ∀ i (g : Fin (k-1) ↪ {j : Fin r // j ≠ i}),
      LinearIndependent ℂ (fun j => F i ((literalMarkOf294 (z ∘ e)).y (g j).val)))
    (hx : LinearIndependent ℂ (fun i => (literalMarkOf294 (z ∘ e)).x (t i)))
    (hy : LinearIndependent ℂ (fun i => (literalMarkOf294 (z ∘ e)).y (t i)))
    (hDim : ∀ i,
      let R := rawRadialSpan313 (z ∘ e)
      let S := extendedContact308 e f z
      let T := rawPairTangent313 (z ∘ e) (t i)
      m ≤ finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ)) :
    ∃ (U V : Type) (_ : Finite U) (_ : Finite V)
      (_ : DecidableEq U) (_ : DecidableEq V) (p : Fin k ↪ U) (q : Fin k ↪ V)
      (P : (Fin a → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (Fin b → ℂ) ≃ₗ[ℂ] (V → ℂ)),
      let S := (extendedContact308 e f z).map
        (physicalCurry344.trans (physicalMatrixTransport342 P Q)).toLinearMap
      ∃ (base : ∀ i, Fin m → literalCrossDomain320 (p i) (q i) S),
        (∀ i, LinearIndependent ℂ (base i)) ∧
        (∀ i j, literalCrossMap320 (p i) (q i) (base i j).val ∈ physicalCellRecord323 p q) ∧
        LinearIndependent ℂ (fun ij : Fin k × Fin m =>
          literalCrossMap320 (p ij.1) (q ij.1) (base ij.1 ij.2).val) := by
  obtain ⟨U,V,hU,hV,dU,dV,p,q,P,Q,hPQ,hKill,hOwn,hSep,hRec⟩ :=
    physical_extended_frame344 e f z t other d F hF hOther hx hy
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype V := Fintype.ofFinite V
  let S := (extendedContact308 e f z).map
    (physicalCurry344.trans (physicalMatrixTransport342 P Q)).toLinearMap
  have hD i : m ≤ finrank ℂ ↥(literalCrossDomain320 (p i) (q i) S) :=
    (hDim i).trans (physical_extended_dimension345 e f z (t i) (p i) (q i)
      P Q (hPQ i).1 (hPQ i).2)
  obtain ⟨base,hB,hI⟩ := physical_low_cross320 p q S other _ hKill hOwn hSep hD
  exact ⟨U,V,hU,hV,dU,dV,p,q,P,Q,base,hB,fun i j => hRec i (base i j),hI⟩

#print axioms physical_low_actual_record346
end
end RectangularH3.FortyEight.SmallWide
