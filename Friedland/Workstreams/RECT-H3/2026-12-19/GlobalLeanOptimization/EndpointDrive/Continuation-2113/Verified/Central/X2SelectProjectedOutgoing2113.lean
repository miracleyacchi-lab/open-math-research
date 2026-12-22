import X2ConcreteOutNext2033
import X2SelectOutgoingKernelGNext2033

namespace RectangularH3.X2
open Module Submodule LinearMap

variable {k E H V : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V]

/-- Keep the actual projected witness Y and its original lift J.  Select
one literal outgoing N and realize the very same physical Out as both
the i.Out chart bank and g.Next (whose span with Ug must be full). -/
theorem x2_select_projected_outgoing2113
    (Ui Ug : Submodule k H) (J : E →ₗ[k] H) (hJ : Function.Injective J) (hU : J.range = Ui)
    (P : H →ₗ[k] V) (hP : P.ker = Ug)
    (Y : E →ₗ[k] V) (hJY : P.comp J = Y) (hY : Function.Surjective Y)
    (W W₀ Wstar S N₀ : Submodule k E) (m : ℕ)
    (hN₀ : finrank k N₀ = m) (hSN : S ≤ N₀) (hNW : Disjoint N₀ W)
    (hN0 : N₀ ⊓ W₀ = ⊥) (hNS : N₀ ⊓ Wstar = S)
    (hWL : finrank k W + m ≤ finrank k E)
    (h0L : finrank k W₀ + m ≤ finrank k E)
    (hstarL : finrank k Wstar + m ≤ finrank k E)
    (hDiff : finrank k Ui ≤ finrank k Ug + 1)
    (hPos : finrank k Ug < finrank k Ui → finrank k S < m ∧ finrank k S < finrank k V) :
    ∃ (N : Submodule k E) (Out : Submodule k H),
      finrank k N = m ∧ S ≤ N ∧ Disjoint N W ∧ N ⊓ W₀ = ⊥ ∧ N ⊓ Wstar = S ∧
      finrank k Out = m + (finrank k H - finrank k Ui) ∧
      (Out.mkQ.comp J).ker = N ∧ Out ⊔ Ui = ⊤ ∧ Out ⊔ Ug = ⊤ := by
  have hMake (N : Submodule k E) (hNR : finrank k N = m)
      (hR : finrank k Ui ≤ finrank k Ug + finrank k (N.map Y)) :
      ∃ O : Submodule k H, finrank k O = m + (finrank k H - finrank k Ui) ∧
        (O.mkQ.comp J).ker = N ∧ O ⊔ Ui = ⊤ ∧ O ⊔ Ug = ⊤ := by
    obtain ⟨O,hd,hK,hI,hG⟩ := x2_concrete_out_next2033 Ui Ug N J hJ hU P hP Y hJY hR
    rw [hNR] at hd
    exact ⟨O,hd,hK,hI,hG⟩
  by_cases hLE : finrank k Ui ≤ finrank k Ug
  · obtain ⟨O,hd,hK,hI,hG⟩ := hMake N₀ hN₀ (le_trans hLE (Nat.le_add_right _ _))
    exact ⟨N₀,O,hN₀,hSN,hNW,hN0,hNS,hd,hK,hI,hG⟩
  · obtain ⟨hM,hV⟩ := hPos (Nat.lt_of_not_ge hLE)
    have hSS : S ≤ Wstar := hNS ▸ (inf_le_right : N₀ ⊓ Wstar ≤ Wstar)
    have hS0 : Disjoint S W₀ := (disjoint_iff.mpr hN0).mono_left hSN
    obtain ⟨N,hN,hS,hW,h0,hstar,x,hx,hNx⟩ :=
      select_outgoing_kernel_77_gnext2033 W W₀ Wstar S m Y hY hV hSS (hNW.mono_left hSN)
        hS0 hWL h0L hstarL hM
    have hRankN : 0 < finrank k (N.map Y) := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨Y x,⟨x,hx,rfl⟩⟩,fun h => hNx (congrArg Subtype.val h)⟩
    obtain ⟨O,hd,hK,hI,hG⟩ := hMake N hN (by omega)
    exact ⟨N,O,hN,hS,hW,h0,hstar,hd,hK,hI,hG⟩

#print axioms x2_select_projected_outgoing2113
end RectangularH3.X2
