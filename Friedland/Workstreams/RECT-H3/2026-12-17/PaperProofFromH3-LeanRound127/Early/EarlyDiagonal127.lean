import MatchingSliceGeometry104
import OfficialCore107

namespace RectangularH3.Backwards107
open scoped Nat BigOperators

private theorem swap_grid127 {a b c r : Nat} (h : GridSpan a b c r) :
    GridSpan b a c r := by
  have he : a*b*c=b*a*c := by rw [Nat.mul_comm a b]
  dsimp only [GridSpan] at h ⊢
  rw [he] at h
  obtain ⟨x,y,z,hs⟩ := h
  refine ⟨y,x,z,?_⟩
  intro T
  obtain ⟨u,v,w,hw⟩ := hs (fun j i k => T i j k)
  refine ⟨v,u,w,?_⟩
  intro i j k
  rw [hw j i k]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Even first-axis diagonal: the archived matching construction, not a
new slot or abstract rank hypothesis. -/
theorem even_diagonal_left127 {k b : Nat} (hk : 2 ≤ k) (hb : 4 ≤ b) :
    Goal (2*k) b (L (2*k) b) := by
  let d := L (2*k) b
  have hden : 2*k+b+d-2 = 2*d := by dsimp [d,L]; omega
  have hd : 0 < 2*d := by dsimp [d,L]; omega
  have hn : 2*k*b*d = (2*d)*(b*k) := by ring
  have he : expected (2*k) b d = b*k := by
    unfold expected
    rw [hden,hn]
    apply Nat.le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).2 le_rfl
    · apply Nat.le_of_mul_le_mul_left _ hd
      exact (ceilDiv_le_iff_le_mul hd).1 le_rfl
  have hsub : d-k+2=b+k := by dsimp [d,L]; omega
  have hmul : k*(d-k)+2*k=b*k+k*k := by
    calc
      _ = k*(d-k+2) := by ring
      _ = _ := by rw [hsub]; ring
  have hN : (2*k-k)*(d-k)-k*k ≤ b*k-2*k := by
    rw [show 2*k-k=k by omega]
    omega
  change GridSpan (2*k) b d (expected (2*k) b d)
  rw [he]
  exact swap_grid127 (Boundary.rectangular_matching_slices104
    (a:=2*k) (b:=d) (c:=b) (r:=b*k) (t:=k)
    (by omega) le_rfl (by dsimp [d,L]; omega) le_rfl hN)

theorem even_diagonal_grid127 {a b : Nat} (ha : 4≤a) (hb : 4≤b)
    (h : Even a ∨ Even b) :
    Goal a b (L a b) := by
  rcases h with ⟨s,hs⟩|⟨s,hs⟩
  · have hEq : a=2*s := by omega
    rw [hEq]
    exact even_diagonal_left127 (k:=s) (b:=b) (by omega) hb
  · have hEq : b=2*s := by omega
    rw [hEq]
    have h0 := swap_grid127 (even_diagonal_left127 (k:=s) (b:=a) (by omega) ha)
    have hL : L (2*s) a=L a (2*s) := by unfold L; omega
    have hR : expected (2*s) a (L (2*s) a)=expected a (2*s) (L a (2*s)) := by
      unfold expected
      rw [hL,Nat.mul_comm (2*s) a,Nat.add_comm (2*s) a]
    rw [hR,hL] at h0
    exact h0

/-- Fully certified early-row hit, including the short formats at the
same critical rank. Projection reselects the smaller coordinate grid. -/
def EarlyEvenDiagonalHit127 (a b c : Nat) : Prop :=
  (Even a ∨ Even b) ∧ c ≤ L a b ∧ expected a b c = expected a b (L a b)

theorem early_even_diagonal_grid127 {a b c : Nat} (h : Strict a b c)
    (hit : EarlyEvenDiagonalHit127 a b c) : Goal a b c := by
  apply grid_on_smaller_critical_plateau hit.2.1 hit.2.2
  obtain ⟨x,y,z,hg⟩ := even_diagonal_grid127 h.first (h.first.trans h.ordered₁) hit.1
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hg⟩

/-- Keep the original cap before excluding a discharged diagonal hit.
Points cannot become newly open below a removed equal-rank point. -/
def afterEvenDiagonal127 (P : Scope) : Scope :=
  fun a b c => P a b c ∧ Cap P a b c ∧ ¬ EarlyEvenDiagonalHit127 a b c

theorem all_after_even_diagonal127 {P : Scope} :
    All P ↔ All (afterEvenDiagonal127 P) := by
  constructor
  · intro h a b c hs hp
    exact h a b c hs hp.1
  · intro h
    apply all_iff_ends.mpr
    intro a b c hs hp hc
    by_cases hit : EarlyEvenDiagonalHit127 a b c
    · exact early_even_diagonal_grid127 hs hit
    · exact h a b c hs ⟨hp,hc,hit⟩

#print axioms even_diagonal_left127
#print axioms even_diagonal_grid127
#print axioms early_even_diagonal_grid127
#print axioms all_after_even_diagonal127
end RectangularH3.Backwards107
