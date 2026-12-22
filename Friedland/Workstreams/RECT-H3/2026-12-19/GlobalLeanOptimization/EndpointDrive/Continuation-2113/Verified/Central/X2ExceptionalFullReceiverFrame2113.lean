import X2ExceptionalEq77Quotient1207
import X2ExceptionalOwnerExact1140

namespace RectangularH3.X2
open Submodule LinearMap Module
variable {k E H V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Realize the (77) kernel and the exceptional Hall basic image in the
actual fixed receiver projection, preserving the original adjacent owner. -/
theorem x2_exceptional_full_receiver_frame2113
    (Ui : Submodule k H) (P : H →ₗ[k] V)
    (W W₀ Wstar S B : Submodule k E) (m : ℕ)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank k (E ⧸ W) ≤ finrank k (H ⧸ Ui))
    (hV : finrank k V = finrank k E - m)
    (hS : S ≤ Wstar) (hSB : S ≤ B) (hW : Disjoint S W) (h0 : Disjoint S W₀)
    (hWL : finrank k W + m ≤ finrank k E)
    (h0L : finrank k W₀ + m ≤ finrank k E)
    (hstarL : finrank k Wstar + m ≤ finrank k E)
    (hm : finrank k S ≤ m) :
    ∃ J : E →ₗ[k] H, Function.Injective J ∧
      Function.Surjective (P.comp J) ∧ finrank k (LinearMap.ker (P.comp J)) = m ∧
      LinearMap.ker (Ui.mkQ.comp J) = W ∧
      Disjoint (LinearMap.ker (P.comp J)) W ∧
      LinearMap.ker (P.comp J) ⊓ W₀ = ⊥ ∧
      LinearMap.ker (P.comp J) ⊓ Wstar = S ∧
      finrank k (B.map (P.comp J)) = min (finrank k V) (finrank k B - finrank k S) := by
  obtain ⟨N,_,hN,hNW,hN₀,hNs,hB⟩ :=
    x2_same_exceptional_77_quotient1207 W W₀ Wstar S B m hS hSB hW h0 hWL h0L hstarL hm
  have hq := N.finrank_quotient_add_finrank
  let e : (E ⧸ N) ≃ₗ[k] V := LinearEquiv.ofFinrankEq _ _ (by omega)
  let Y := e.toLinearMap.comp N.mkQ
  have hker : LinearMap.ker Y = N := by
    change LinearMap.ker (e.toLinearMap.comp N.mkQ) = N
    rw [LinearMap.ker_comp_of_ker_eq_bot _ e.ker, N.ker_mkQ]
  have hW' : ∀ x ∈ W, Y x = 0 → x = 0 := by
    intro x hx hy
    have hz : x ∈ LinearMap.ker Y := hy
    rw [hker] at hz
    exact Submodule.disjoint_def.mp hNW x hz hx
  obtain ⟨J,hJ,hY,hQ⟩ := x2_exceptional_owner_exact1140 Ui W P Y hP hDim hW'
  have hYS : Function.Surjective Y := e.surjective.comp N.mkQ_surjective
  refine ⟨J,hJ,hY.symm ▸ hYS,?_,hQ,?_,?_,?_,?_⟩
  · rw [hY,hker]
    exact hN
  · simpa [hY,hker] using hNW
  · simpa [hY,hker] using hN₀
  · simpa [hY,hker] using hNs
  · rw [hY,hV]
    change finrank k (B.map (e.toLinearMap.comp N.mkQ)) = _
    rw [Submodule.map_comp,LinearEquiv.finrank_map_eq]
    exact hB

#print axioms x2_exceptional_full_receiver_frame2113
end RectangularH3.X2
