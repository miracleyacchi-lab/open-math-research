import Mathlib

namespace ResearchVerification

/-- A common (K+1)-element selected subset would contradict the overlap bound.
    Research candidate; not an H2 proof. -/
theorem overlap_pick_injective {ι α : Type*} [DecidableEq α]
    (S T : ι → Finset α) (K : ℕ)
    (hsub : ∀ i, T i ⊆ S i)
    (hcard : ∀ i, (T i).card = K + 1)
    (hover : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ K) :
    Function.Injective T := by
  intro i j hij
  by_contra hne
  have hs : T i ⊆ S i ∩ S j := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hsub i hx, hsub j (by simpa only [← hij] using hx)⟩
  have hc : K + 1 ≤ (S i ∩ S j).card := by
    simpa only [hcard] using Finset.card_le_card hs
  have ho := hover i j hne
  omega

end ResearchVerification

#print axioms ResearchVerification.overlap_pick_injective
