import Five812CutP380853
import FiveTrueRightGap0933
import P36ScopeSmallDeficitFacts0812
import P36ExtraAncestorNegatives0812
namespace RectangularH3.Backwards107
theorem five_p39_true_right_gap0933 {b c : ℕ}
    (hs : Strict 5 b c) (ht : c=smallRankHigh0225 5 b (expected 5 b c))
    (hp : scopeAfterFive8120853 5 b c) : b+5≤c := by
  have h36 : scopeAfterSeven77170711 5 b c := hp.1.1.1
  obtain ⟨hM,hPS,hfirst,hbottom⟩ := p36_scope_small_deficit_ancestor_facts0812 h36
  apply five_true_right_gap_of_inputs0933 hs ht hM hPS
    (p36_no_oddPencilActualHit2320_0812 h36)
    (p36_no_activePermutationHit0338_0812 h36)
    (p36_no_activeGroupedHit0411_0812 h36)
    (hfirst rfl) (hbottom rfl)
  · rintro ⟨m,hm,hb,hc⟩
    exact p36_no_fiveGapTwoOddHit0534_0812 h36 ⟨m,hm,rfl,hb,hc⟩
  · rintro ⟨m,hm,hb,hc⟩
    exact p36_no_fiveGapTwoEvenHit0615_0812 h36 ⟨m,hm,rfl,hb,hc⟩
  · intro hb hc
    exact hp.2.2 ⟨rfl,hb,hc⟩
  · intro hb hc
    exact hp.1.1.2.2 ⟨rfl,hb,hc⟩
  · intro hb hc
    exact hp.1.2.2 ⟨rfl,hb,hc⟩
#print axioms five_p39_true_right_gap0933
end RectangularH3.Backwards107
