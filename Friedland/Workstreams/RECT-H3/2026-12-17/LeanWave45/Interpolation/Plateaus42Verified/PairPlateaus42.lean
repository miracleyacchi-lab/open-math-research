import PairFamilyChart39
import PlateauEndpoint

/-! Exact integer-grid applications of the three-discount construction.
Only scalar arithmetic is dispatched by decide. All tangent spans are
obtained from the actual packet construction at an upper endpoint, then
projected and regridded at smaller dimensions on the same rank plateau. -/
namespace RectangularH3.Split26.Pair39.Discount.Plateaus42

set_option maxHeartbeats 600000

/-- One upper-end witness per critical-rank plateau. -/
theorem top_15_64 : GridSpan 15 64 419 811 :=
  triple_grid (j:=2) (L:=16) (U:=16) (M:=31) (V:=31) (X:=62) (Y:=62)
    (n:=1) (m:=13) (r:=0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem top_18_50 : GridSpan 18 50 413 776 :=
  triple_grid (j:=2) (L:=9) (U:=9) (M:=17) (V:=17) (X:=33) (Y:=33)
    (n:=0) (m:=1) (r:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem top_19_34 : GridSpan 19 34 315 556 :=
  triple_grid (j:=2) (L:=5) (U:=5) (M:=9) (V:=9) (X:=17) (Y:=17)
    (n:=0) (m:=1) (r:=18)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem range_of_top {a b c lo hi r : ℕ} (hab : 2≤a+b) (hr : 0<r)
    (hr' : r≤a*b) (hp : 0<L a b+lo)
    (hlo : (r-1)*L a b<(a*b-r+1)*lo)
    (hhi : (a*b-r)*hi≤r*L a b)
    (h₁ : lo≤c) (h₂ : c≤hi) (g : GridSpan a b hi r) :
    GridSpan a b c (expected a b c) := by
  have e := (critical_plateau (a:=a) (b:=b) (c:=c)
      hab hr hr' (by omega)).mpr
    ⟨hlo.trans_le (Nat.mul_le_mul_left _ h₁),
      (Nat.mul_le_mul_left _ h₂).trans hhi⟩
  rw [e]
  exact grid_of_complex (span_project_last h₂ (complex_of_grid g))

theorem interval_15_64 {c : ℕ} (lo : 416≤c) (hi : c≤419) :
    GridSpan 15 64 c (expected 15 64 c) :=
  range_of_top (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) lo hi top_15_64

theorem interval_18_50 {c : ℕ} (lo : 410≤c) (hi : c≤413) :
    GridSpan 18 50 c (expected 18 50 c) :=
  range_of_top (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) lo hi top_18_50

theorem interval_19_34 {c : ℕ} (lo : 312≤c) (hi : c≤315) :
    GridSpan 19 34 c (expected 19 34 c) :=
  range_of_top (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) lo hi top_19_34

/-- Key preservation without importing the large census. -/
theorem keyed {a b c : ℕ} (h : Strict a b c)
    (keys : (a=15 ∧ b=64 ∧ deficit a b c=149) ∨
      (a=18 ∧ b=50 ∧ deficit a b c=124) ∨
      (a=19 ∧ b=34 ∧ deficit a b c=90)) :
    GridSpan a b c (expected a b c) := by
  have hb := h.ordered₂
  rcases keys with ⟨rfl,rfl,hE⟩ | ⟨rfl,rfl,hE⟩ | ⟨rfl,rfl,hE⟩
  · have hr : expected 15 64 c=811 := by unfold deficit at hE; omega
    have bounds := (critical_plateau (a:=15) (b:=64) (c:=c) (r:=811)
      (by decide) (by decide) (by decide) (by unfold L; omega)).mp hr
    norm_num [L] at bounds
    exact interval_15_64 (by omega) (by omega)
  · have hr : expected 18 50 c=776 := by unfold deficit at hE; omega
    have bounds := (critical_plateau (a:=18) (b:=50) (c:=c) (r:=776)
      (by decide) (by decide) (by decide) (by unfold L; omega)).mp hr
    norm_num [L] at bounds
    exact interval_18_50 (by omega) (by omega)
  · have hr : expected 19 34 c=556 := by unfold deficit at hE; omega
    have bounds := (critical_plateau (a:=19) (b:=34) (c:=c) (r:=556)
      (by decide) (by decide) (by decide) (by unfold L; omega)).mp hr
    norm_num [L] at bounds
    exact interval_19_34 (by omega) (by omega)

#print axioms top_15_64
#print axioms top_18_50
#print axioms top_19_34
#print axioms keyed
end RectangularH3.Split26.Pair39.Discount.Plateaus42
