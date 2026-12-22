import P31GlobalRankTop0411
import ExactLargeDeficit0450
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

/-- Seven geometrical leaves depend on just three finite boxes of (a,b,r).
No individual rank-top or G9 witness is asserted by this reduction. -/
def FiniteLeafRegion0450 (a b : ℕ) : Prop :=
  (13≤a ∧ a≤24 ∧ b≤64) ∨ (25≤a ∧ a≤47 ∧ b<400*a)

theorem finite_leaf_rank_bounds0450 {a b c : ℕ} (hs : Strict a b c)
    (hd : 3*b<deficit a b c) (h : FiniteLeafRegion0450 a b) :
    (13≤a ∧ a≤24 ∧ b≤64 ∧ expected a b c≤1343) ∨
    (25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ expected a b c≤8227) ∨
    (25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧
      expected a b c≤827155) := by
  have hr := (large_deficit_rank_budget_iff0450 hs).mp hd
  rcases h with h | h
  · left
    obtain ⟨ha,hA,hb⟩ := h
    have hh : (a-3)*b≤21*64 := Nat.mul_le_mul (by omega) hb
    exact ⟨ha,hA,hb,by omega⟩
  · obtain ⟨ha,hA,hb⟩ := h
    by_cases hB : b<4*a
    · right; left
      have hb' : b≤187 := by omega
      have hh : (a-3)*b≤44*187 := Nat.mul_le_mul (by omega) hb'
      exact ⟨ha,hA,hB,hb',by omega⟩
    · right; right
      have hb' : b≤18799 := by omega
      have hh : (a-3)*b≤44*18799 := Nat.mul_le_mul (by omega) hb'
      exact ⟨ha,hA,by omega,hb,hb',by omega⟩

/-- Only the seven finite-axis leaf inputs are compressed; the unbounded
    early, smallDeficit, firstAxes, largeFirst, smallWide, outer inputs remain. -/
def SevenFiniteLeafInputs0450 (Q : Scope) : Prop :=
  ∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c →
    3*b<deficit a b c → FiniteLeafRegion0450 a b →
    GridSpan a b c (expected a b c)

def RemainingUnboundedLeafInputs0450 (Q : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    7≤a → a≤12 → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    48≤a → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    13≤a → a≤24 → 65≤b → GridSpan a b c (expected a b c)) ∧
  (∀ {a b c}, Strict a b c → Q a b c → L a b+5≤c → 3*b<deficit a b c →
    25≤a → a≤47 → 400*a≤b → GridSpan a b c (expected a b c))

theorem reduced_leaf_boxes_iff0450 (Q : Scope) :
    ReducedLeafInputs0013 Q ↔ RemainingUnboundedLeafInputs0450 Q ∧ SevenFiniteLeafInputs0450 Q := by
  constructor
  · intro h
    refine ⟨⟨h.early,h.smallDeficit,h.firstAxes,h.largeFirst,h.smallWide,h.outer⟩,?_⟩
    intro a b c hs hq hl hd hb
    rcases hb with ⟨ha,hA,hB⟩ | ⟨ha,hA,hB⟩
    · by_cases hlow : c+6≤2*L a b
      · exact h.smallLower hs hq hl hd ha hA hB hlow
      · by_cases h34 : b≤34
        · exact h.smallUpper34 hs hq hl hd ha hA h34 (by omega)
        · exact h.smallUpper35 hs hq hl hd ha hA (by omega) hB (by omega)
    · by_cases hw : 4*a≤b
      · by_cases ht : c≤L a b+b
        · exact h.braid hs hq hl hd ha hA hw hB ht
        · exact h.projective hs hq hl hd ha hA hw hB (by omega)
      · by_cases hlow : c+6≤2*L a b
        · exact h.centered hs hq hl hd ha hA (by omega) hlow
        · exact h.upper47 hs hq hl hd ha hA (by omega) (by omega)
  · rintro ⟨⟨hE,hD,hF,hL,hW,hO⟩,hB⟩
    refine ⟨hE,hD,hF,hL,hW,?_,?_,?_,hO,?_,?_,?_,?_⟩
    · intro a b c hs hq hl hd ha hA hb _
      exact hB hs hq hl hd (.inl ⟨ha,hA,hb⟩)
    · intro a b c hs hq hl hd ha hA hb _
      exact hB hs hq hl hd (.inl ⟨ha,hA,by omega⟩)
    · intro a b c hs hq hl hd ha hA _ hb _
      exact hB hs hq hl hd (.inl ⟨ha,hA,hb⟩)
    · intro a b c hs hq hl hd ha hA _ hb _
      exact hB hs hq hl hd (.inr ⟨ha,hA,hb⟩)
    · intro a b c hs hq hl hd ha hA _ hb _
      exact hB hs hq hl hd (.inr ⟨ha,hA,hb⟩)
    · intro a b c hs hq hl hd ha hA hb _
      exact hB hs hq hl hd (.inr ⟨ha,hA,by omega⟩)
    · intro a b c hs hq hl hd ha hA hb _
      exact hB hs hq hl hd (.inr ⟨ha,hA,by omega⟩)

theorem official_p31_iff_finite_boxes0450 :
    H3Exact ↔ RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p31OrderedHits0411) ∧
      SevenFiniteLeafInputs0450 (orderedRankTopGuard0411 p31OrderedHits0411) :=
  official_p31_iff_rank_top_leaves0411.trans (reduced_leaf_boxes_iff0450 _)

#print axioms finite_leaf_rank_bounds0450
#print axioms reduced_leaf_boxes_iff0450
#print axioms official_p31_iff_finite_boxes0450
end RectangularH3.Backwards107
