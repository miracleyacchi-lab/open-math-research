import CenteredHallFiniteCycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators
namespace RectangularH3.Centered

theorem hallEdge_nonneg (S D : ℤ → ℤ) (k j : ℤ) (d : ℕ) :
    0≤hallEdge S D k j d := by
  unfold hallEdge hallOverlap
  exact le_max_left _ _

theorem finiteHallEdge_nonneg (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ)
    (Q k : ℤ) (j : Fin n) (d : ℕ) :
    0≤finiteHallEdge n hn sp dp Q k j d :=
  hallEdge_nonneg _ _ _ _ _

theorem hall_count_cast_sum {m : ℕ} (v : Fin m → ℤ) (hv : ∀ i, 0≤v i) :
    ((∑ i, (v i).toNat : ℕ):ℤ) = ∑ i, v i := by
  push_cast
  exact Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hv i))

/-- Partition integer source/destination slots directly by certified
edge multiplicities. No general matching witness is introduced. -/
noncomputable def slots_of_hall_marginal {w M : ℕ} (v : Fin (w+1) → ℤ)
    (hn : ∀ i, 0≤v i) (h : ∑ i,v i=(M:ℤ)) :
    Fin M ≃ (Σ d : Fin (w+1), Fin (v d).toNat) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum := hall_count_cast_sum v hn
    exact_mod_cast h.symm.trans hsum.symm)

/-- Two exact slot partitions using the *same* winding-corrected cyclic
edge table. The row is indexed from receiver i+w along its legal window. -/
theorem finiteHall_slot_partitions (n : ℕ) (hn : 0<n) (sp dp : Fin n → ℤ)
    (Q k : ℤ) (w : ℕ)
    (hS : Monotone (hallLift n hn sp Q)) (hD : Monotone (hallLift n hn dp Q))
    (low : ∀ j : Fin n, hallLift n hn sp Q (j.val:ℤ) ≤
       hallLift n hn dp Q ((j.val:ℤ)+w)+k)
    (high : ∀ j : Fin n, hallLift n hn dp Q (j.val:ℤ)+k ≤
       hallLift n hn sp Q (j.val:ℤ))
    (i : ℤ) (j : Fin n) (mS mD : ℕ)
    (hs : hallLift n hn sp Q ((j.val:ℤ)+1)-hallLift n hn sp Q j.val=(mS:ℤ))
    (hd : hallLift n hn dp Q (i+w+1)-hallLift n hn dp Q (i+w)=(mD:ℤ)) :
    Nonempty (Fin mS ≃ (Σ d : Fin (w+1), Fin (finiteHallEdge n hn sp dp Q k j d.val).toNat)) ∧
    Nonempty (Fin mD ≃ (Σ d : Fin (w+1),
      Fin (finiteHallEdge n hn sp dp Q k (hallResidue n hn (i+d.val)) (w-d.val)).toNat)) := by
  apply And.intro
  · refine ⟨slots_of_hall_marginal _ (fun d => finiteHallEdge_nonneg _ _ _ _ _ _ _ _) ?_⟩
    have h := finiteHallEdge_col_sum n hn sp dp Q k w hS hD low high j
    rw [hs] at h
    rw [Finset.sum_fin_eq_sum_range]
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  · refine ⟨slots_of_hall_marginal _ (fun d => finiteHallEdge_nonneg _ _ _ _ _ _ _ _) ?_⟩
    have h := finiteHallEdge_row_sum n hn sp dp Q k w hS hD low high i
    rw [hd] at h
    rw [Finset.sum_fin_eq_sum_range]
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]

#print axioms finiteHall_slot_partitions
end RectangularH3.Centered
