import ThirdG9OddPairSelector1352
import ThirdG9NormalizedOwnerTransport1034
import ThirdG9OwnerGuard0945

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

theorem g9_odd_pair_owner_dets1328 {a b r u : ℕ} {I J : Type*}
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (owners : Fin u → Fin r) (raw : G9BridgeRaw0453 a b r → ℂ)
    (h : eval raw (g9OwnerGuard0945 σ τ owners) ≠ 0) :
    (g9OwnerHead1034 σ (fun i j => raw (.inl (.inl (owners i,j))))).det ≠ 0 ∧
    (g9OwnerHead1034 τ (fun i j => raw (.inl (.inr (owners i,j))))).det ≠ 0 := by
  rw [g9_owner_guard_eval0945] at h
  exact ⟨fun hL => h (mul_eq_zero.mpr (Or.inl hL)),
    fun hR => h (mul_eq_zero.mpr (Or.inr hR))⟩

end
end RectangularH3.ThirdG9
