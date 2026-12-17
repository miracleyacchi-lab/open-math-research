import CenteredCyclicNumeric
import CenteredPaperChoice

namespace RectangularH3.Centered.Histogram
variable {m n e K : ℕ}

/-- Both packets can occupy disjoint slots. This discharges the entire
threshold family without examining either of the paper's masks. -/
theorem separated_capacity (w : Fin m → ℕ) (z : Fin n → ℕ)
    (room : m + n ≤ e) (hw : ∀ i, w i ≤ K) (hz : ∀ j, z j ≤ K)
    (t : ℕ) (ht : t ≤ K+1) :
    paddedCount e w t + paddedCount e z (K+1-t) ≤ e := by
  classical
  have ha {l} (v : Fin l → ℕ) {s : ℕ} (hs : s ≠ 0) : paddedCount e v s ≤ l := by
    rw [paddedCount, if_neg hs]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hb {l} (v : Fin l → ℕ) (hv : ∀ i, v i ≤ K) : paddedCount e v (K+1) = 0 := by
    rw [paddedCount,if_neg (by omega : K+1 ≠ 0)]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    have hh := mem_above.mp h
    have hu := hv i
    omega
  rcases eq_or_ne t 0 with h0 | h0
  · subst t
    rw [Nat.sub_zero,hb z hz]
    simp [paddedCount]
  rcases eq_or_ne t (K+1) with hK | hK
  · subst t
    rw [Nat.sub_self, hb w hw]
    simp [paddedCount]
  exact (Nat.add_le_add (ha w h0) (ha z (by omega))).trans room

end RectangularH3.Centered.Histogram

namespace RectangularH3.Centered.FloorRoster.Plan
open Packet Histogram
noncomputable section
variable {a b c r : ℕ}

theorem grid_of_separated_numerical (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hp : ∀ g, size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (room : ∀ g, size r (reverse g ⟨1,by omega⟩) + size r (reverse g ⟨2,by omega⟩)
      ≤ (D.cyclicBanks ha hn hc g).e)
    (slope : ∀ g, D.diff (reverse g ⟨1,by omega⟩) < (D.cyclicBanks ha hn hc g).k ∧
      D.diff (reverse g ⟨2,by omega⟩) < (D.cyclicBanks ha hn hc g).k)
    (demand : ∀ g, (D.cyclicBanks ha hn hc g).e * (D.cyclicBanks ha hn hc g).k -
      (r-size r g-size r (reverse g ⟨0,by omega⟩)) ≤
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).primaryWeight
          (D.paint (reverse g ⟨1, by omega⟩)) v - 1)) +
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).secondaryWeight
          (D.paint (reverse g ⟨2, by omega⟩)) v - 1))) :
    GridSpan a b c r := by
  refine D.grid_of_numerical_masks ha hn hc hp hs ?_ demand
  intro g t ht
  apply separated_capacity _ _ (room g) _ _ t ht
  · intro v
    have rawBound (paint : ℕ → ℕ) (k d u v : ℕ) :
        rawWeight paint k d u v ≤ 1+d := by
      unfold rawWeight
      simpa using List.length_filter_le (fun j => rawColor paint k v j == u) (List.range d)
    have hh := rawBound (D.paint (reverse g ⟨1,by omega⟩))
      (D.round.core (reverse g ⟨1,by omega⟩)) (D.diff (reverse g ⟨1,by omega⟩)) g.val v.val
    change rawWeight _ _ _ _ _ ≤ _
    have hp' := (slope g).1
    exact hh.trans (by omega)
  · intro v
    have rawBound (paint : ℕ → ℕ) (k d u v : ℕ) :
        rawWeight paint k d u v ≤ 1+d := by
      unfold rawWeight
      simpa using List.length_filter_le (fun j => rawColor paint k v j == u) (List.range d)
    have hh := rawBound (D.paint (reverse g ⟨2,by omega⟩))
      (D.round.core (reverse g ⟨2,by omega⟩)) (D.diff (reverse g ⟨2,by omega⟩)) g.val v.val
    change rawWeight _ _ _ _ _ ≤ _
    have hs' := (slope g).2
    exact hh.trans (by omega)

#print axioms grid_of_separated_numerical
end
end RectangularH3.Centered.FloorRoster.Plan
