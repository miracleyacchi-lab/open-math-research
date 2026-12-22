import CenteredCyclicCard

namespace RectangularH3.Centered.Bank.PairBook
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

theorem delivered_weights (P : PairBook B) (paint₁ paint₂ : ℕ → ℕ)
    (h₁ : ∀ v : Fin (C.roster.n (B.idx P.primary.succ)),
      paint₁ v.val = (C.color (C.roster.block (B.idx P.primary.succ) v)).val)
    (h₂ : ∀ v : Fin (C.roster.n (B.idx P.secondary.succ)),
      paint₂ v.val = (C.color (C.roster.block (B.idx P.secondary.succ) v)).val) :
    P.map.delivered =
      ((∑ v, (P.primaryWeight paint₁ v - 1))) + (∑ v, (P.secondaryWeight paint₂ v - 1)) := by
  classical
  unfold SlotMap.delivered
  rw [Fintype.sum_sigma]
  have he (j : Fin B.depth) :
      (∑ v, (P.map.derivative j v).length) =
      ((if j = P.primary then (∑ v, (P.primaryWeight paint₁ v - 1)) else 0) +
       (if j = P.secondary then (∑ v, (P.secondaryWeight paint₂ v - 1)) else 0)) := by
    by_cases hp : j = P.primary
    · subst j
      simp only [if_neg P.distinct,add_zero,if_true]
      refine Finset.sum_congr rfl fun v _ => ?_
      have heq := weight_eq P.map P.primary (by simp [map,active]) paint₁ h₁ v
      simp only [SlotMap.labelRows,List.length_cons,List.length_map] at heq
      unfold primaryWeight
      omega
    by_cases hs : j = P.secondary
    · subst j
      simp only [if_neg P.distinct.symm,zero_add,if_true]
      refine Finset.sum_congr rfl fun v _ => ?_
      have heq := weight_eq P.map P.secondary (by simp [map,active]) paint₂ h₂ v
      simp only [SlotMap.labelRows,List.length_cons,List.length_map] at heq
      unfold secondaryWeight
      omega
    simp [hp,hs,SlotMap.derivative,map,active]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

#print axioms delivered_weights
end
end RectangularH3.Centered.Bank.PairBook

namespace RectangularH3.Centered.FloorRoster.Plan
open Packet Histogram
noncomputable section
variable {a b c r : ℕ}

theorem grid_of_numerical_masks (D : Plan a b r) (ha : 4 ≤ a) (hn : D.next = succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0, by omega⟩) ≤ c)
    (hp : ∀ g, size r (reverse g ⟨1, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2, by omega⟩) ≤ (D.cyclicBanks ha hn hc g).e)
    (cap : ∀ g t, t ≤ (D.cyclicBanks ha hn hc g).k + 1 →
      paddedCount (D.cyclicBanks ha hn hc g).e
        ((D.cyclicPairs ha hn hc hp hs g).primaryWeight (D.paint (reverse g ⟨1, by omega⟩))) t +
      paddedCount (D.cyclicBanks ha hn hc g).e
        ((D.cyclicPairs ha hn hc hp hs g).secondaryWeight (D.paint (reverse g ⟨2, by omega⟩)))
        ((D.cyclicBanks ha hn hc g).k+1-t) ≤ (D.cyclicBanks ha hn hc g).e)
    (demand : ∀ g, (D.cyclicBanks ha hn hc g).e * (D.cyclicBanks ha hn hc g).k -
      (r-size r g-size r (reverse g ⟨0,by omega⟩)) ≤
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).primaryWeight
          (D.paint (reverse g ⟨1, by omega⟩)) v - 1)) +
        (Finset.sum Finset.univ (fun v => (D.cyclicPairs ha hn hc hp hs g).secondaryWeight
          (D.paint (reverse g ⟨2, by omega⟩)) v - 1))) :
    GridSpan a b c r := by
  apply D.grid_of_cyclic_acceptance ha hn hc hp hs cap
  intro g
  rw [D.cyclic_label_card ha hn hc]
  rw [Bank.PairBook.delivered_weights _ (D.paint (reverse g ⟨1,by omega⟩))
    (D.paint (reverse g ⟨2,by omega⟩)) (fun v => D.paint_agrees _ v) (fun v => D.paint_agrees _ v)]
  exact demand g

#print axioms grid_of_numerical_masks
end
end RectangularH3.Centered.FloorRoster.Plan
