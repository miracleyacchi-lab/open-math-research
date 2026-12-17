import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card

namespace RectangularH3.Centered.Histogram

open Finset

def above {e : ℕ} (f : Fin e → ℕ) (t : ℕ) : Finset (Fin e) :=
  univ.filter fun i => t ≤ f i

theorem mem_above {e t : ℕ} {f : Fin e → ℕ} {i : Fin e} :
    i ∈ above f t ↔ t ≤ f i := by
  simp [above]

/-- Threshold guards characterize slot capacity for oppositely ordered
zero-padded lists. The endpoints also check both maximum loads. -/
theorem opposite_iff {e K : ℕ} (A B : Fin e → ℕ)
    (ha : Monotone A) (hb : Antitone B) :
    (∀ j, A j + B j ≤ K) ↔
      ∀ t ≤ K + 1, (above A t).card + (above B (K + 1 - t)).card ≤ e := by
  constructor
  · intro cap t ht
    have hd : Disjoint (above A t) (above B (K + 1 - t)) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have hA := mem_above.mp hi
      have hB := mem_above.mp hj
      have h := cap i
      omega
    have h := Finset.card_le_card (Finset.subset_univ (above A t ∪ above B (K + 1 - t)))
    rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at h
    exact h
  · intro guards j
    by_contra hn
    have bad : K < A j + B j := Nat.lt_of_not_ge hn
    let t := min (A j) (K + 1)
    have ht : t ≤ K + 1 := min_le_right _ _
    have hA : t ≤ A j := min_le_left _ _
    have hB : K + 1 - t ≤ B j := by
      by_cases h : A j ≤ K + 1
      · dsimp [t]
        rw [min_eq_left h]
        omega
      · dsimp [t]
        have h' : K + 1 < A j := Nat.lt_of_not_ge h
        rw [min_eq_right h'.le]
        omega
    have cover : above A t ∪ above B (K + 1 - t) = univ := by
      ext i
      simp only [Finset.mem_union, mem_above, Finset.mem_univ, iff_true]
      rcases le_total j i with h | h
      · exact Or.inl (hA.trans (ha h))
      · exact Or.inr (hB.trans (hb h))
    have hj : j ∈ above A t ∩ above B (K + 1 - t) :=
      Finset.mem_inter.mpr ⟨mem_above.mpr hA, mem_above.mpr hB⟩
    have hi := Finset.card_pos.mpr ⟨j, hj⟩
    have h := Finset.card_union_add_card_inter (above A t) (above B (K + 1 - t))
    rw [cover, Finset.card_univ, Fintype.card_fin] at h
    have hm := guards t ht
    omega

/-- Budget closure for the exact cyclic primitive equation. Index by donor,
so its primary receiver has demand `X i` and receives the preceding
donor's secondary total. A natural primitive is obtained by a common
translation if the arithmetic checker computes the primitive over Int. -/
theorem automatic_delivery {n : ℕ} (prev : Fin n → Fin n)
    (U S X slack : Fin n → ℕ) (shift : ℕ)
    (step : ∀ i, U i + X i + slack i = U (prev i) + S i)
    (bounds : ∀ i, U i + shift ≤ S i) :
    ∀ i, S i - (U i + shift) + (U (prev i) + shift) =
      X i + slack i := by
  intro i
  have h := step i
  have h' := bounds i
  omega

#print axioms opposite_iff
#print axioms automatic_delivery
end RectangularH3.Centered.Histogram
