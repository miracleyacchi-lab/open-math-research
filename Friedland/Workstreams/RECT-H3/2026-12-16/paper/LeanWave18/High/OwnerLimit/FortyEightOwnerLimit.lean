import FortyEightFullLimit
import FortyEightBalancedExit

/-! All moving radials are specialized at once to the assigned owner columns.
The generic incidence may use different finite profiles at different marks. -/
namespace RectangularH3.FortyEight
open Module
variable {I : Type*} [Finite I] {a b c r : ℕ}

def MarkedIncidence (a b r : ℕ) (H N ρ : I → ℕ) (budget : I → ℝ)
    (outside : ∀ i, Fin (N i) ↪ Fin r) : Prop :=
  Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
    ∃ i, FullIncidence (r + H i) (ρ i) (budget i)
      (fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
      (fun u k => z (outside i u,Sum.inl k)))

theorem owner_limit (H N ρ : I → ℕ) (budget : I → ℝ)
    (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hg : MarkedIncidence a b r H N ρ budget outside)
    (owner : Fin r → Fin b) (x : Fin r × Fin a → ℂ) :
    ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧ BalancedIncidence (r + H i) (ρ i) (budget i)
      (fun t => Pi.single (owner t) (fun k => x (t,k)))
      (fun u k => x (outside i u,k)) := by
  let z : Fin r × (Fin a ⊕ Fin b) → ℂ :=
    fun u => Sum.elim (fun k => x (u.1,k)) (fun j => if j = owner u.1 then 1 else 0) u.2
  have h := full_limit (fun i => r + H i) N ρ budget
    (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
    (fun i z u k => z (outside i u,Sum.inl k))
    (fun _ _ _ => (continuous_apply _).mul (continuous_apply _))
    (fun _ _ _ => continuous_apply _) hg z
  have he : (fun (t : Fin r) (j : Fin b) (k : Fin a) => z (t,Sum.inr j) * z (t,Sum.inl k)) =
      (fun t => Pi.single (owner t) (fun k => x (t,k))) := by
    funext t j k
    by_cases hj : j = owner t
    · subst j
      simp [z]
    · simp [z,hj]
  rw [he] at h
  exact h

theorem strict_owner_limit (hs : Strict a b c) (H N ρ : I → ℕ) (budget : I → ℝ)
    (outside : ∀ i, Fin (N i) ↪ Fin (expected a b c))
    (hg : MarkedIncidence a b (expected a b c) H N ρ budget outside) :
    ∃ e : OwnerLabels (count a b (deficit a b c)) ≃ Fin (expected a b c),
      Contact.Generic (fun x : Fin (expected a b c) × Fin a → ℂ =>
        LinearIndependent ℂ (fun t : Fin (expected a b c) => fun k : Fin a × Fin b =>
          x (t,k.1) * (if k.2 = (e.symm t).1 then 1 else 0)) ∧
        BalancedExit a b (deficit a b c) (expected a b c) e x ∧
        ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
          BalancedIncidence (expected a b c + H i) (ρ i) (budget i)
            (fun t => Pi.single (e.symm t).1 (fun k => x (t,k)))
            (fun u k => x (outside i u,k))) := by
  obtain ⟨e,h⟩ := strict_balanced_exit hs
  exact ⟨e,h.mono (fun x hx => ⟨hx.1,hx.2,owner_limit H N ρ budget outside hg
    (fun t => (e.symm t).1) x⟩)⟩

#print axioms owner_limit
#print axioms strict_owner_limit
end RectangularH3.FortyEight
