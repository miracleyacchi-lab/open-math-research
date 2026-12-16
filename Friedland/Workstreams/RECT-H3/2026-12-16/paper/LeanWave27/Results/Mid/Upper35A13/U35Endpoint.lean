import U35Compact
import U35Bridge
import U35Reg13

namespace RectangularH3.SplitBatch27.Upper35

/-- Explicit deficit cap, including the band endpoint 2L−5. -/
theorem deficit_le {a b c : ℕ} (h : Strict a b c)
    (hc : 2 * L a b ≤ c + 5) : deficit a b c ≤ upper a b := by
  have ha := h.first
  have hb := h.ordered₁
  have hl : 6 ≤ L a b := by unfold L; omega
  obtain ⟨hr,hr'⟩ := expected_pos_lt_product h
  have he := ((critical_plateau (by omega : 2≤a+b) hr hr'.le (by omega : 0 < L a b+c)).mp
    (rfl : expected a b c = expected a b c)).2
  have ha₁ : a*b=deficit a b c+expected a b c := by unfold deficit; omega
  change deficit a b c ≤ a*b*L a b/(3*L a b-5)
  apply (Nat.le_div_iff_mul_le (show 0 < 3*L a b-5 by omega)).mpr
  calc
    _ ≤ deficit a b c * (L a b+c) := Nat.mul_le_mul_left _ (by omega)
    _ = deficit a b c * L a b + deficit a b c * c := by rw [Nat.mul_add]
    _ ≤ deficit a b c * L a b + expected a b c * L a b := Nat.add_le_add_left he _
    _ = a*b*L a b := by rw [← Nat.add_mul,←ha₁]

theorem grid {a b c : ℕ} (routes : ∀ {z}, z ∈ compact a 30 → Routed z)
    (h : Strict a b c) (ha : a≤24) (hb : 35≤b) (hu : b≤64)
    (hc : 2*L a b ≤ c+5) (hd : 3*b < deficit a b c) :
    GridSpan a b c (expected a b c) := by
  let cap := Upper a b - 1
  have hh := h.upper
  have hcap : c ≤ cap := by unfold cap; omega
  have htop := strict_plateauTop_of_cap h hcap (by unfold cap; omega)
  obtain ⟨hct,_,hr,_⟩ := plateauTop_spec h hcap
  let t := plateauTop a b (expected a b c) cap
  apply grid_from_plateauTop h hcap
  apply complex_of_grid
  by_cases hh₁ : simple a b t = true
  · exact simple_grid htop hh₁
  have hr' := expected_pos_lt_product h
  have he : a*b-deficit a b c=expected a b c := by unfold deficit; omega
  have heq : t = endFor a b (deficit a b c) := by
    unfold endFor
    rw [he]
    rfl
  have hlt : 2*(a+b-2)≤t+5 := by change c≤t at hct; unfold L at hc; omega
  have hrk : Packet.Atlas.rank a b t = a*b-deficit a b c :=
    (rank_eq a b t).trans (hr.trans he.symm)
  have hneed : need a b (deficit a b c) = some (a+32*b+4096*t) := by
    simp [need,← heq,hrk,hh₁,hd,hlt]
  have hmem := mem_compact hneed hd (deficit_le h hc) hb (by omega : b<30+35)
  have hg := grid_of_routed (routes hmem)
  rw [show (a+32*b+4096*t)%32=a by omega,
      show (a+32*b+4096*t)/32%128=b by omega,
      show (a+32*b+4096*t)/4096=t by omega] at hg
  exact hg

/-- The first full width strip.  The lower cutoff includes c=2L−5 and
the deficit inequality is exactly the Upper35 field qualification. -/
theorem grid13 {b c : ℕ} (h : Strict 13 b c) (hb : 35≤b) (hu : b≤64)
    (hc : 2*L 13 b ≤ c+5) (hd : 3*b < deficit 13 b c) :
    GridSpan 13 b c (expected 13 b c) :=
  grid routed13 h (by decide) hb hu hc hd

theorem span13 {b c : ℕ} (h : Strict 13 b c) (hb : 35≤b) (hu : b≤64)
    (hc : 2*L 13 b ≤ c+5) (hd : 3*b < deficit 13 b c) : SpanAt 13 b c :=
  complex_of_grid (grid13 h hb hu hc hd)

#print axioms deficit_le
#print axioms grid
#print axioms grid13
#print axioms span13
end RectangularH3.SplitBatch27.Upper35
