import LowDeficitInterval127

/-! Actual GridSpan handoff for width-free low deficit. The terminal
and penultimate geometric witnesses are proved in the archived
Boundary/Nodal theories; only the remaining endpoint outputs are
arguments to the wrapper. This does not assert all of SECOND/THIRD. -/
namespace RectangularH3.LowDeficit127
open scoped Nat

theorem expected_pos {a b c : Nat} (h : Strict a b c) :
    0 < expected a b c := by
  have ha := h.first
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hden : 0 < a+b+c-2 := by omega
  have hprod : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  by_contra! hz
  unfold expected at hz
  have hzero := (_root_.ceilDiv_le_iff_le_mul hden).mp hz
  simp only [Nat.mul_zero, Nat.le_zero] at hzero
  omega

theorem long_of_low_deficit {a b c : Nat} (h : Strict a b c) (ha : 13 ≤ a)
    (hE : deficit a b c ≤ 3*b) : 3*L a b < c := by
  let r := expected a b c
  let e := deficit a b c
  have hR : 0 < r := expected_pos h
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hden : 0 < a+b+c-2 := by omega
  have hUpper : r ≤ a*b := by
    change a*b*c ⌈/⌉ (a+b+c-2) ≤ a*b
    apply (_root_.ceilDiv_le_iff_le_mul hden).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by omega)
  have hsum : r-1+(e+1)=a*b := by dsimp [e,deficit,r]; omega
  have hL : 0 < L a b := by unfold L; omega
  have hD : 0 < L a b+c := by omega
  have hcrit := (critical_plateau (a := a) (b := b) (c := c) (r := r)
    (by omega) hR hUpper hD).mp rfl
  have hleft : (r-1)*L a b < (e+1)*c := hcrit.1
  have hStrict : a*b*L a b < (e+1)*(L a b+c) := by
    rw [←hsum,Nat.add_mul,Nat.mul_add]
    omega
  by_contra! hc
  have hlen : L a b+c ≤ 4*L a b := by omega
  have he : e+1 ≤ 3*b+1 := Nat.succ_le_succ hE
  have hprod₁ := Nat.mul_le_mul he hlen
  have hprod₂ : (3*b+1)*(4*L a b) ≤ a*b*L a b := by
    rw [←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have h13 : 13*b ≤ a*b := Nat.mul_le_mul_right b ha
    have hm : (3*b+1)*4 = 12*b+4 := by ring
    rw [hm]
    omega
  exact (not_lt_of_ge (hprod₁.trans hprod₂)) hStrict

private theorem complex_of_concrete_grid {a b c r : Nat} (h : GridSpan a b c r) :
    ComplexSpan a b c r := by
  obtain ⟨x,y,z,w⟩ := h
  exact ⟨fun t i => ((x t i).val : ℂ),fun t j => ((y t j).val : ℂ),
     fun t k => ((z t k).val : ℂ),w⟩

/-- An actual endpoint witness at any larger point of the same critical
interval suffices. Reinterpolate at the smaller dimension, rather than
reusing the endpoint's (potentially larger) integer grid. -/
theorem concrete_grid_from_live_point {a b c d e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b) (he : 0 < e) (hR : 0 < a*b-e)
    (hc : liveLo a b e ≤ c) (hcd : c ≤ d) (hd : d ≤ liveHi a b e)
    (hw : GridSpan a b d (a*b-e)) : GridSpan a b c (expected a b c) := by
  obtain ⟨_,_,hE⟩ := (live_iff ha hab he hR).mpr ⟨hc,hcd.trans hd⟩
  have hr : expected a b c = a*b-e := by unfold deficit at hE; omega
  rw [hr]
  exact grid_of_complex (span_project_last hcd (complex_of_concrete_grid hw))

#print axioms long_of_low_deficit
#print axioms concrete_grid_from_live_point
end RectangularH3.LowDeficit127
