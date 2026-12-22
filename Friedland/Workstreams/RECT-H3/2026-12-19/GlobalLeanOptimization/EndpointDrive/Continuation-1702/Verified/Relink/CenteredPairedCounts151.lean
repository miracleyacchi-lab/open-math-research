import CenteredPaired150

/-! The lifted two-packet load is precisely the scalar sum of the
paired entries, including one ordinary row per placed evaluation.
No counts from dormant donors are included before completing the slots. -/
namespace RectangularH3.Centered.Bank.PairBook
open Packet SlotMap
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}
variable (P : PairBook B)

def primaryLoad (k : Fin B.e) : ℕ :=
  ∑ v, if P.first v = k then (P.map.labelRows P.primary v).length else 0

def secondaryLoad (k : Fin B.e) : ℕ :=
  ∑ v, if P.second v = k then (P.map.labelRows P.secondary v).length else 0

theorem donor_load (k : Fin B.e) (j : Fin B.depth) :
    (P.map.instructions j k).length =
      ∑ v : Fin (C.roster.n (B.idx j.succ)), credit (P.map.impact j v) k.val := by
  classical
  rw [P.map.local_load,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem primary_load (k : Fin B.e) :
    (P.map.instructions P.primary k).length = P.primaryLoad k := by
  rw [P.donor_load,primaryLoad]
  refine Finset.sum_congr rfl fun v _ => ?_
  change credit ((P.tag P.primary v).map Fin.val, (P.map.labelRows P.primary v).length) k.val = _
  simp [P.tag_primary,credit,Fin.ext_iff]

theorem secondary_load (k : Fin B.e) :
    (P.map.instructions P.secondary k).length = P.secondaryLoad k := by
  rw [P.donor_load,secondaryLoad]
  refine Finset.sum_congr rfl fun v _ => ?_
  change credit ((P.tag P.secondary v).map Fin.val, (P.map.labelRows P.secondary v).length) k.val = _
  simp [P.tag_secondary,credit,Fin.ext_iff]

theorem other_load (k : Fin B.e) (j : Fin B.depth)
    (hp : j ≠ P.primary) (hs : j ≠ P.secondary) :
    (P.map.instructions j k).length = 0 := by
  have h : P.map.active j = false := decide_eq_false (not_or.mpr ⟨hp,hs⟩)
  rw [P.donor_load]
  simp [impact,P.empty j h,credit]

theorem paired_load (k : Fin B.e) :
    P.map.load k = P.primaryLoad k + P.secondaryLoad k := by
  classical
  unfold SlotMap.load
  have eq : (∑ j ∈ ({P.primary,P.secondary} : Finset (Fin B.depth)),
          (P.map.instructions j k).length) =
      ∑ j, (P.map.instructions j k).length :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ h => by
      have hj : j ≠ P.primary ∧ j ≠ P.secondary := not_or.mp (by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using h)
      exact P.other_load k j hj.1 hj.2
  rw [←eq, Finset.sum_pair P.distinct, P.primary_load,P.secondary_load]

/-- The paired scalar guards of the paper suffice for the exact H3-style
critical grid, with all filler labels and the geometric rank witnesses
constructed rather than supplied as extra hypotheses. -/
theorem grid_of_paired_counts (B : ∀ g, Bank C g c) (P : ∀ g, PairBook (B g))
    (cap : ∀ g k, (P g).primaryLoad k + (P g).secondaryLoad k ≤ (B g).k)
    (demand : ∀ g,
      (B g).e * (B g).k - Fintype.card (SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r :=
  grid_of_paired_books B P (fun g k => (P g).paired_load k ▸ cap g k) demand

#print axioms paired_load
#print axioms grid_of_paired_counts
end
end RectangularH3.Centered.Bank.PairBook
