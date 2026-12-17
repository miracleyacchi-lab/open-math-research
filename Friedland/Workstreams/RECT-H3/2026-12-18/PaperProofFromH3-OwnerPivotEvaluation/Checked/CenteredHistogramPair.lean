import CenteredPairedCounts151
import CenteredHistogram
import Mathlib.Data.Fin.Tuple.Sort

namespace RectangularH3.Centered
open Finset Packet

theorem Histogram.card_comp {e : ℕ} (f : Fin e → ℕ)
    (p : Equiv.Perm (Fin e)) (t : ℕ) :
    (Histogram.above (f ∘ p) t).card = (Histogram.above f t).card := by
  have h : (Histogram.above (f ∘ p) t).map p.toEmbedding = Histogram.above f t := by
    ext j
    simp only [Finset.mem_map, Histogram.mem_above, Function.comp_apply, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨p.symm j, by simpa using hj, p.apply_symm_apply j⟩
  rw [← h, Finset.card_map]

namespace Bank.PairBook

noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

def reindex (P : PairBook B) (p q : Equiv.Perm (Fin B.e)) : PairBook B where
  primary := P.primary
  secondary := P.secondary
  distinct := P.distinct
  first := P.first.trans p.symm.toEmbedding
  second := P.second.trans q.symm.toEmbedding

theorem first_reindex (P : PairBook B) (p q : Equiv.Perm (Fin B.e)) (k : Fin B.e) :
    (P.reindex p q).primaryLoad k = P.primaryLoad (p k) := by
  unfold primaryLoad
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : p.symm (P.first v) = k ↔ P.first v = p k := Equiv.symm_apply_eq p
  change (if p.symm (P.first v) = k then
    ((P.reindex p q).map.labelRows P.primary v).length else 0) = _
  rw [if_congr h]
  · rfl
  · rfl

theorem second_reindex (P : PairBook B) (p q : Equiv.Perm (Fin B.e)) (k : Fin B.e) :
    (P.reindex p q).secondaryLoad k = P.secondaryLoad (q k) := by
  unfold secondaryLoad
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : q.symm (P.second v) = k ↔ P.second v = q k := Equiv.symm_apply_eq q
  change (if q.symm (P.second v) = k then
    ((P.reindex p q).map.labelRows P.secondary v).length else 0) = _
  rw [if_congr h]
  · rfl
  · rfl

def sorted (P : PairBook B) : PairBook B :=
  P.reindex (Tuple.sort P.primaryLoad)
    (Fin.revPerm.trans (Tuple.sort P.secondaryLoad))

theorem sorted_capacity (P : PairBook B)
    (cap : ∀ t ≤ B.k + 1,
      (Histogram.above P.primaryLoad t).card +
      (Histogram.above P.secondaryLoad (B.k + 1 - t)).card ≤ B.e) :
    ∀ k, P.sorted.primaryLoad k + P.sorted.secondaryLoad k ≤ B.k := by
  let p := Tuple.sort P.primaryLoad
  let q := Fin.revPerm.trans (Tuple.sort P.secondaryLoad)
  have ha : Monotone (P.primaryLoad ∘ p) := Tuple.monotone_sort _
  have hb : Antitone (P.secondaryLoad ∘ q) := by
    intro i j h
    exact Tuple.monotone_sort P.secondaryLoad (Fin.rev_le_rev.mpr h)
  have hh := (Histogram.opposite_iff _ _ ha hb).2
    (fun t h => by simpa only [Histogram.card_comp] using cap t h)
  intro k
  change (P.reindex p q).primaryLoad k + (P.reindex p q).secondaryLoad k ≤ B.k
  rw [first_reindex, second_reindex]
  exact hh k

theorem grid_of_histograms (B : ∀ g, Bank C g c) (P : ∀ g, PairBook (B g))
    (cap : ∀ g t, t ≤ (B g).k + 1 →
      (Histogram.above (P g).primaryLoad t).card +
      (Histogram.above (P g).secondaryLoad ((B g).k + 1 - t)).card ≤ (B g).e)
    (demand : ∀ g,
      (B g).e * (B g).k - Fintype.card (SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r :=
  grid_of_paired_counts B (fun g => (P g).sorted)
    (fun g => (P g).sorted_capacity (cap g)) demand

#print axioms grid_of_histograms
end
end Bank.PairBook
end RectangularH3.Centered
