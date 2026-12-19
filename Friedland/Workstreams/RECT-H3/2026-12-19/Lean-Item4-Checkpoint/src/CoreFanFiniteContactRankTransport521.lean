import CoreFanContactRelabel292
import CoreFanSubsetFlag459

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial RectangularH3.Contact
noncomputable section

theorem marked_subset_outside_relabel521 {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Finset I) (h : U.card=V.card) (i j : I) (hi : i∉U) (hj : j∉V) :
    ∃ π : Equiv.Perm I, π i=j ∧ ∀ l, l∈U ↔ π l∈V := by
  obtain ⟨ρ,hρ⟩ := same_card_has_relabel459 U V h
  let τ : Equiv.Perm I := Equiv.swap (ρ i) j
  have hr : ρ i∉V := fun m => hi ((hρ i).mpr m)
  have hτ (k : I) (hk : k∈V) : τ k=k :=
    Equiv.swap_apply_of_ne_of_ne (fun e => hr (e ▸ hk)) (fun e => hj (e ▸ hk))
  have hτ' (k : I) : k∈V ↔ τ k∈V := by
    constructor
    · intro hk
      rwa [hτ k hk]
    · intro hk
      have hfix := hτ (τ k) hk
      change Equiv.swap (ρ i) j (Equiv.swap (ρ i) j k) = τ k at hfix
      rw [Equiv.swap_apply_self] at hfix
      exact hfix.symm ▸ hk
  exact ⟨ρ.trans τ,Equiv.swap_apply_left _ _,fun l => (hρ l).trans (hτ' (ρ l))⟩

/-- If each finite candidate is decided on a generic open, and generic
existence is known, a permutation transport proves all the candidates
on a common open, not just the pointwise existential selection. -/
theorem generic_finite_contact_rank_transport521 {σ I : Type*} [Fintype I]
    (A : (σ → ℂ) → Prop) (P : I → (σ → ℂ) → Prop)
    (hA : Generic A) (hSome : Generic (fun x => ∃ i, P i x))
    (hRank : ∀ i, Generic (P i) ∨ Generic (fun x => ¬ P i x))
    (hMove : ∀ i j, ∃ π : Equiv.Perm σ, ∀ x, A x → P i (x ∘ π) → P j x) :
    Generic (fun x => ∀ i, P i x) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  have hex : ∃ i, Generic (P i) := by
    by_contra! hn
    have hNone : Generic (fun x => ∀ i, ¬ P i x) :=
      generic_forall (fun i => (hRank i).resolve_left (hn i))
    obtain ⟨x,⟨i,hix⟩,hx⟩ := (hSome.and hNone).nonempty
    exact hx i hix
  obtain ⟨i,hi⟩ := hex
  apply generic_forall
  intro j
  obtain ⟨π,hπ⟩ := hMove i j
  exact (hA.and (fan_contact_generic_relabel292 hi π)).mono (fun x hx => hπ x hx.1 hx.2)

#print axioms marked_subset_outside_relabel521
#print axioms generic_finite_contact_rank_transport521
end
end RectangularH3.FortyEight.SmallWide
