import Plateau

/-!
# Maximal critical-rank representatives without enumerating third axes

For any strictly admissible point, the formula computes the largest point in
the same rank plateau below a specified cap. Projection of a single witness
there covers the entire interval. No assertion about tangent space is inferred
from arithmetic alone.
-/

namespace RectangularH3
open scoped Nat

def plateauTop (a b r cap : Nat) : Nat :=
  min cap (r * L a b / (a * b - r))

theorem expected_pos_lt_product {a b c : Nat} (h : Strict a b c) :
    0 < expected a b c ∧ expected a b c < a*b := by
  have ha := h.first
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hc := h.upper
  have hcd : c ≤ a*b-1 := by
    have hm : (a-1)*(b-1) ≤ a*b := Nat.mul_le_mul (by omega) (by omega)
    unfold Upper at hc
    omega
  have hd : a+b+c-2 = L a b + c := by unfold L; omega
  have hden : 0 < L a b + c := by unfold L; omega
  have hL : 1 ≤ L a b := by unfold L; omega
  have hprod : 1 ≤ a*b := Nat.mul_pos (by omega) (by omega)
  have hn : 0 < a*b*c := Nat.mul_pos (by omega) (by omega)
  unfold expected
  rw [hd]
  constructor
  · by_contra! hz
    have := (_root_.ceilDiv_le_iff_le_mul hden).mp hz
    simp only [mul_zero] at this
    omega
  · have hle : a*b*c ≤ (L a b+c)*(a*b-1) := by
      have ht : c ≤ L a b * (a*b-1) :=
        hcd.trans (by simpa using Nat.mul_le_mul_right (a*b-1) hL)
      have hn' : a*b*c = (a*b-1)*c+c := by
        have he : a*b = a*b-1+1 := by omega
        calc
          a*b*c = (a*b-1+1)*c := congrArg (· * c) he
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      rw [hn', Nat.add_mul, Nat.mul_comm c]
      omega
    have := (_root_.ceilDiv_le_iff_le_mul hden).mpr hle
    omega

theorem plateauTop_spec {a b c cap : Nat} (h : Strict a b c) (hcap : c ≤ cap) :
    let r := expected a b c
    let top := plateauTop a b r cap
    c ≤ top ∧ top ≤ cap ∧ expected a b top = r ∧
      ∀ c', c' ≤ cap → expected a b c' = r → c' ≤ top := by
  dsimp only
  let r := expected a b c
  let top := plateauTop a b r cap
  change c ≤ top ∧ top ≤ cap ∧ expected a b top = r ∧ _
  have hr : 0 < r ∧ r < a*b := expected_pos_lt_product h
  have hE : 0 < a*b-r := by omega
  have ha := h.first
  have hab := h.ordered₁
  have h₂ : 2 ≤ a+b := by omega
  have hL : 0 < L a b := by unfold L; omega
  have hden (x : Nat) : 0 < L a b+x := by omega
  obtain ⟨lo,hi⟩ := (critical_plateau h₂ hr.1 hr.2.le (hden c)).mp (rfl : expected a b c = r)
  have hdiv : c ≤ r * L a b / (a*b-r) := by
    exact (Nat.le_div_iff_mul_le hE).2 (by rwa [Nat.mul_comm])
  have hct : c ≤ top := le_min hcap hdiv
  refine ⟨hct, min_le_left .., ?_, ?_⟩
  · apply (critical_plateau h₂ hr.1 hr.2.le (hden top)).2
    constructor
    · exact lo.trans_le (Nat.mul_le_mul_left _ hct)
    · have htop : top ≤ r * L a b / (a*b-r) := min_le_right ..
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hE).1 htop
  · intro c' hc' he
    have hi' := ((critical_plateau h₂ hr.1 hr.2.le (hden c')).1 he).2
    exact le_min hc' ((Nat.le_div_iff_mul_le hE).2 (by rwa [Nat.mul_comm]))

theorem strict_plateauTop_of_cap {a b c cap : Nat} (h : Strict a b c)
    (hcap : c ≤ cap) (hup : cap < Upper a b) :
    Strict a b (plateauTop a b (expected a b c) cap) := by
  obtain ⟨hlo,hhi,_,_⟩ := plateauTop_spec h hcap
  exact ⟨h.first,h.ordered₁,h.ordered₂.trans_le hlo,hhi.trans_lt hup⟩

/-- Compress any bounded third-axis interval to its endpoint at each rank.
This formal connection reduces the number of geometric certificates required;
it does not generate the endpoint witness itself. -/
theorem grid_from_plateauTop {a b c cap : Nat} (h : Strict a b c) (hcap : c ≤ cap)
    (hend : SpanAt a b (plateauTop a b (expected a b c) cap)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hlo,_,hr,_⟩ := plateauTop_spec h hcap
  exact grid_on_smaller_critical_plateau hlo hr.symm hend

/-- A grid certificate is also a complex witness, with precisely the same
factor arrays. Useful for sharing a certified endpoint across formats. -/
theorem complex_of_grid {a b c r : Nat} (h : GridSpan a b c r) :
    ComplexSpan a b c r := by
  obtain ⟨x,y,z,hw⟩ := h
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, hw⟩

/-- A sparse atlas lists only nonempty rank-plateau endpoints. Its concrete
certificate proof may use independent modules indexed by rank; there is no
loop descending through the intervening third axes. -/
theorem grid_from_rank_atlas {a b c cap : Nat} (h : Strict a b c)
    (hcap : c ≤ cap) (hup : cap < Upper a b)
    (hatlas : ∀ r, 0 < r → r < a*b →
      let top := plateauTop a b r cap
      Strict a b top → expected a b top = r → GridSpan a b top r) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hr, hprod⟩ := expected_pos_lt_product h
  obtain ⟨_, _, he, _⟩ := plateauTop_spec h hcap
  have hv := hatlas _ hr hprod (strict_plateauTop_of_cap h hcap hup) he
  apply grid_from_plateauTop h hcap
  unfold SpanAt
  rw [he]
  exact complex_of_grid hv

#print axioms complex_of_grid
#print axioms grid_from_rank_atlas
#print axioms expected_pos_lt_product
#print axioms plateauTop_spec
#print axioms strict_plateauTop_of_cap
#print axioms grid_from_plateauTop
end RectangularH3
