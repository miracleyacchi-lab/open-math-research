import Five812CutP380853
import P37EarlyAncestorFacts0853
import EarlyLowerOddP26Width0225
import EarlyBoundaryEvenScope0225

namespace RectangularH3.Backwards107

/-- The genuine seam in the latest cumulative root is both odd and
quadratically narrow. No new Scope or Cap; no candidate is asserted live. -/
theorem p39_seam_remaining0933 {a b c : ℕ}
    (hs : Strict a b c) (ha : 7≤a) (hc : c=L a b)
    (hp : scopeAfterFive8120853 a b c) :
    ∃ h m, 3≤h ∧ a=2*h+1 ∧ b=2*m+1 ∧ c=2*m+2*h ∧ h≤m ∧
      m+1<h*(h-1) := by
  have hp24 := (p37_early_ancestor_facts0853 hp.1.1).2.1
  obtain ⟨hao,hbo⟩ := early_boundary_p24_both_odd0225 hs hc hp24
  let h := a/2
  let m := b/2
  have hh : 3≤h := by dsimp[h]; omega
  have ha' : a=2*h+1 := by dsimp[h]; omega
  have hb' : b=2*m+1 := by dsimp[m]; omega
  have hc' : c=2*m+2*h := by unfold L at hc; omega
  have hm : h≤m := by have := hs.ordered₁; omega
  have hp26 := (p37_early_ancestor_facts0853 hp.1.1).2.2.1
  rw [ha',hb',hc'] at hs hp26
  exact ⟨h,m,hh,ha',hb',hc',hm,odd_lower_p26_width0225 hh hs hp26⟩

#print axioms p39_seam_remaining0933
end RectangularH3.Backwards107
