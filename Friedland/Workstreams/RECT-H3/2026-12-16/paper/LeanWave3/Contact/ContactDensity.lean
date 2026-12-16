import ContactOpen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Complex.Basic

namespace RectangularH3.Contact

open MvPolynomial

/-- A principal polynomial open meets every nonempty Euclidean open. -/
theorem principal_meets_euclidean {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℂ) (hp : P ≠ 0)
    (S : Set (σ → ℂ)) (ho : IsOpen S) (hn : S.Nonempty) :
    ∃ x ∈ S, eval x P ≠ 0 := by
  classical
  obtain ⟨z,hz⟩ := hn
  obtain ⟨U,hU,hle⟩ := isOpen_pi_iff'.mp ho z hz
  have hi (i : σ) : (U i).Infinite :=
    infinite_of_mem_nhds (z i) ((hU i).1.mem_nhds (hU i).2)
  choose F hF hcard using fun i => (hi i).exists_subset_card_eq (P.degreeOf i + 1)
  by_contra! h
  apply hp
  apply eq_zero_of_eval_zero_at_prod_finset P F
  · intro i; rw [hcard]; exact Nat.lt_succ_self _
  · intro x hx
    exact h x (hle (fun i _ => hF i (hx i)))

theorem Generic.meets_euclidean {σ : Type*} [Finite σ]
    {P : (σ → ℂ) → Prop} (g : Generic P)
    (S : Set (σ → ℂ)) (ho : IsOpen S) (hn : S.Nonempty) :
    ∃ x ∈ S, P x := by
  obtain ⟨p,hp,h⟩ := g
  obtain ⟨x,hx,hp'⟩ := principal_meets_euclidean p hp S ho hn
  exact ⟨x,hx,h x hp'⟩

#print axioms Generic.meets_euclidean
end RectangularH3.Contact
