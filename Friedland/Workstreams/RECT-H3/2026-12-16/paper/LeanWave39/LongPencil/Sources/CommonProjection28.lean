import LinkedProjection28
import MarkReindex

/-! Common-open permutation arguments only use generic transport,
    not compatibility at exceptional points. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {σ I J : Type*} [Fintype I] [Fintype J] {N ρ : ℕ}

theorem common_projection28
    (M : Matrix I J (MvPolynomial σ ℂ)) (e : Fin N ↪ J)
    (U : (σ → ℂ) → Submodule ℂ (Fin N → ℂ))
    (hu : Contact.Generic (fun x => (LinearMap.ker (M.map (eval x)).mulVecLin).map
      (retain28 e) = U x))
    (hsym : ∀ π : Equiv.Perm (Fin N), ∃ τ : Equiv.Perm σ,
      Contact.Generic (fun x => ∀ v ∈ U (x ∘ τ), v ∘ π ∈ U x)) :
    Contact.Generic (fun x =>
      ∀ s t : Fin ρ ↪ Fin N, finrank ℂ ((U x).map (restrict28 s)) =
        finrank ℂ ((U x).map (restrict28 t))) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨P,hP,hc⟩ := generic_projection_constant28 M e ρ
  have hg := hP.and hu
  apply hg.mono
  intro x hx
  have same (y : σ → ℂ) (hy : P y ∧
      (LinearMap.ker (M.map (eval y)).mulVecLin).map (retain28 e) = U y)
      (s : Fin ρ ↪ Fin N) :
      finrank ℂ ((U x).map (restrict28 s)) = finrank ℂ ((U y).map (restrict28 s)) := by
    rw [← hx.2,← hy.2]
    exact hc x y hx.1 hy.1 s
  have hle (s t : Fin ρ ↪ Fin N) :
      finrank ℂ ((U x).map (restrict28 t)) ≤ finrank ℂ ((U x).map (restrict28 s)) := by
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair s t s.injective t.injective
    obtain ⟨τ,hτ⟩ := hsym π
    obtain ⟨z,⟨hz,hy⟩,hv⟩ := ((hg.and (OneSided.generic_reindex τ _ hg)).and hτ).nonempty
    rw [same (z ∘ τ) hy t,same z hz s]
    apply Submodule.finrank_mono
    rintro _ ⟨v,hv',rfl⟩
    refine ⟨v ∘ π,hv v hv',?_⟩
    funext i
    change v (π (s i)) = v (t i)
    rw [hπ]
  exact fun s t => le_antisymm (hle t s) (hle s t)

#print axioms common_projection28
end
end RectangularH3.FortyEight
