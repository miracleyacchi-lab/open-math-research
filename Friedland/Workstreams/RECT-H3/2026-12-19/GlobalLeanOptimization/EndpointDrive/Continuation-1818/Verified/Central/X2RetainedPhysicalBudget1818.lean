import X2ActualNormalizedReceiver0203
import X2CotypeNeighborQuot1702

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule

variable {G : Type} {B Q T A D : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)]
  {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Plane" => (fun (x : CotypeCoord1352 G b m → ℂ) u =>
  LinearMap.range (Matrix.mulVecLin (cotypeOwnerEval1352 x u)))

/-- Complete the original physical label shape with explicit, fixed Fin
types. The count of Out slots comes from the very same retained ambient
intersection at x and literal owner frame J. It is not another witness
or a choice of labels depending on y. -/
theorem x2_retained_physical_budget1818
    (x : CotypeCoord1352 G b m → ℂ) (u v : G)
    (J : (F u → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    (hJ : Function.Injective J)
    (hRange : J.range = Plane x u)
    (hI : finrank ℂ (Plane x u ⊓ Plane x v : Submodule ℂ (Fin b → ℂ)) =
      m u + m v - b)
    (hn : Fintype.card (F u) = m u)
    (hD : Fintype.card (D u) ≤ m u + m v - b)
    (hA : Fintype.card (A u) + (m u + m v - b) ≤ m u) :
    let d := m u + m v - b
    let OC := Fin (d - Fintype.card (D u))
    let EC := Fin (m u - (Fintype.card (A u) + d))
    Nonempty (F u ≃ A u ⊕ (D u ⊕ OC) ⊕ EC) ∧
      Fintype.card (D u) + Fintype.card OC =
        finrank ℂ (((Plane x v).mkQ.comp J).ker) := by
  intro d OC EC
  let U := Plane x u
  let V := Plane x v
  let O := (V.mkQ.comp J).ker
  change J.range = U at hRange
  change finrank ℂ (U ⊓ V : Submodule ℂ (Fin b → ℂ)) = d at hI
  have he : O.map J = U ⊓ V := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hRange ▸ (show J q ∈ J.range from ⟨q,rfl⟩),
        (Submodule.Quotient.mk_eq_zero V).mp hq⟩
    · intro hz
      have hU : z ∈ U := hz.1
      rw [← hRange] at hU
      obtain ⟨q,rfl⟩ := hU
      exact ⟨q,(Submodule.Quotient.mk_eq_zero V).mpr hz.2,rfl⟩
  have hdim : finrank ℂ O = d := by
    calc
      finrank ℂ O = finrank ℂ (O.map J) := (Submodule.equivMapOfInjective J hJ O).finrank_eq
      _ = d := he.symm ▸ hI
  have hcOut : Fintype.card (D u) + Fintype.card OC = d := by
    change Fintype.card (D u) + Fintype.card (Fin (d - Fintype.card (D u))) = d
    rw [Fintype.card_fin]
    change Fintype.card (D u) ≤ d at hD
    omega
  have hc : Fintype.card (F u) = Fintype.card (A u ⊕ (D u ⊕ OC) ⊕ EC) := by
    rw [hn]
    simp only [Fintype.card_sum, hcOut]
    change m u = Fintype.card (A u) + (d +
      Fintype.card (Fin (m u - (Fintype.card (A u) + d))))
    rw [Fintype.card_fin]
    change Fintype.card (A u) + d ≤ m u at hA
    omega
  exact ⟨⟨Fintype.equivOfCardEq hc⟩,hcOut.trans hdim.symm⟩

#print axioms x2_retained_physical_budget1818
end RectangularH3.X2
