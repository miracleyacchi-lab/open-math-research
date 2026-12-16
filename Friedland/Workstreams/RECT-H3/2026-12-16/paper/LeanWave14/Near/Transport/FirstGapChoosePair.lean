import FirstGapPairRouting
import Mathlib.Data.Finset.Prod

open scoped BigOperators
namespace Friedland.RectH3.FirstGap

/-- Choose a pair not occupied by a filled star or a triple, then route
all pair packets without using it. Candidate classes W,H permit type-preserving
identification with the physical forbidden pair; no permutation is claimed here. -/
theorem route_pairs_avoiding_untouched {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (s : ι → ℕ) (d : κ → ℕ) (W : Finset ι) (H : Finset κ)
    (occupied : Finset (ι × κ))
    (hne : occupied.card < W.card * H.card)
    (heq : ∑ r, s r = ∑ c, d c)
    (hfit : ∀ i ∈ W, ∀ j ∈ H, s i + d j ≤ ∑ r, s r) :
    ∃ (i : ι) (j : κ), i ∈ W ∧ j ∈ H ∧ (i,j) ∉ occupied ∧
      ∃ f : PacketCopies s ≃ PacketCopies d,
        ∀ x : PacketCopies s, x.1 = i → (f x).1 ≠ j := by
  have hc : occupied.card < (W ×ˢ H).card := by
    simpa only [Finset.card_product] using hne
  obtain ⟨⟨i,j⟩, hp, ho⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
  exact ⟨i,j,hi,hj,ho,assign_pair_packets s d i j heq (hfit i hi j hj)⟩

#print axioms route_pairs_avoiding_untouched
end Friedland.RectH3.FirstGap

namespace Friedland.RectH3.FirstGap

/-- In the even plan h senders place two stars and h senders place one.
Triples occupy at most n additional cells. -/
theorem even_occupied_lt {h n used : ℕ} (hn : 1 ≤ n)
    (hwide : 2*h+n+n-1 < h*(n-2)) (hused : used ≤ 3*h+n) :
    used < h*n := by
  have h2 : 2 ≤ n := by
    by_contra! hh
    have h0 : n-2 = 0 := by omega
    rw [h0,Nat.mul_zero] at hwide
    omega
  have hsplit : h*(n-2) + 2*h = h*n := by
    rw [Nat.mul_comm 2 h, ← Nat.mul_add, Nat.sub_add_cancel h2]
  omega

/-- In the odd plan each of the D senders places one filled star and
at most n triples are used. -/
theorem odd_occupied_lt {D n k used : ℕ} (hk : 1 ≤ k)
    (hwide : D+n+k-1 < D*(k-1)) (hused : used ≤ D+n) :
    used < D*k := by
  have hmul : D*(k-1) ≤ D*k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

#print axioms even_occupied_lt
#print axioms odd_occupied_lt
end Friedland.RectH3.FirstGap
