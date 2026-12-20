import ThirdFiniteAllocationGridResidualNext
import ThirdUnified109
import ThirdThinRemainder109
import ThirdMatchingResidueActualNext
import ThirdFiniteAllocationGridLatestNext

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Matching already covers the k-family: it is absorbed by r=0.
Do not charge WingAOP individually when the actual Archive is supplied. -/
def ThirdArchiveMatchHitAllAllocNext (a b : ℕ) : Prop :=
  (∃ s, ThirdThin107 a b s) ∧
    (a*b % ((a+b-2)+(a+b+1)) ≤ 2 ∨
      a*b % ((a+b-2)+(a+b+1)) + 1 = (a+b-2)+(a+b+1))

theorem third_archive_match_all_alloc_grid_next {a b : ℕ} (h : ThirdArchiveMatchHitAllAllocNext a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨⟨s,hs⟩,hp⟩ := h
  have ha : 4≤a := by have ht := hs.1.1; omega
  have hab : a≤b := hs.1.2.1
  have hfit := (matching_residue_actual_next ha hab).mpr hp
  have hfit' : a*b-expected a b (nextGap109 a b) ≤ smallerOwners109 a b*(a+b-2) := hfit
  exact third_gap_thin_remainder_grid109 hs ((third_remainder_fits_iff109 ha hab).mp hfit')

def ThirdArchiveActualHitAllAllocNext (a b : ℕ) : Prop :=
  ThirdUnifiedHit109 a b ∨ ThirdArchiveMatchHitAllAllocNext a b ∨
    (∃ p ∈ thirdAllocationPacksLatestNext, p.hit a b) ∨
    (∃ p ∈ thirdAllocationPacksResidualNext, p.hit a b)

theorem third_archive_actual_all_alloc_grid_next {a b : ℕ} (h : ThirdArchiveActualHitAllAllocNext a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases h with h|h|h|h
  · exact known_unified_grid109 h
  · exact third_archive_match_all_alloc_grid_next h
  · exact third_finite_grid_latest_next h
  · exact third_finite_grid_residual_next h

#print axioms third_archive_match_all_alloc_grid_next
#print axioms third_archive_actual_all_alloc_grid_next
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46

def thirdArchiveExactAllAllocResidualNext (P K : Scope) : Scope :=
  afterHit P (fun a b c =>
    thirdResolved ThirdArchiveActualHitAllAllocNext a b c ∨ historical K a b c)

theorem all_after_third_archive_actual_all_alloc_next {P K : Scope} (m : Middle) (w : Archive K) :
    All P ↔ OpenCells (thirdArchiveExactAllAllocResidualNext P K) :=
  all_after_third m w third_archive_actual_all_alloc_grid_next

theorem strict_after_third_archive_actual_all_alloc_next {K : Scope} (m : Middle) (w : Archive K) :
    Reference.H3 ↔ OpenCells (thirdArchiveExactAllAllocResidualNext full K) := by
  rw [Reference.strict_literal, official_iff_ends, ← all_iff_ends]
  exact all_after_third_archive_actual_all_alloc_next m w

theorem literal_child_after_third_archive_actual_all_alloc_next {K : Scope} (m : Middle) (w : Archive K) :
    Reference.H2 ↔ OpenCells (thirdArchiveExactAllAllocResidualNext child K) :=
  Reference.child_literal.trans (all_after_third_archive_actual_all_alloc_next m w)

theorem archive_exact_all_alloc_no_wing_next {P K : Scope} {a b : Nat}
    (h : Need (thirdArchiveExactAllAllocResidualNext P K) a b (a+b+1)) : ¬wing a b := by
  intro hw
  have he : a+b+1≤L a b+4 := by unfold L; omega
  exact h.active.2.2 (.inr (.inr (.inr ⟨hw,.inl he⟩)))

#print axioms strict_after_third_archive_actual_all_alloc_next
#print axioms literal_child_after_third_archive_actual_all_alloc_next
#print axioms archive_exact_all_alloc_no_wing_next
end RectangularH3.Backwards107
