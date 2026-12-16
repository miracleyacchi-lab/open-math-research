import NarrowResidual27
import NarrowGeom27

/-! The surviving endpoint obligations require actual complex spanning only,
not a prescribed shape of AOP derivation or certificate. -/
namespace RectangularH3.SplitBatch27.Narrow
open Packet

def Close (a : ℕ) (todo : List ℕ) : Prop :=
  ∀ ⦃b c⦄, Strict a b c → b ≤ 34 → 2 * L a b ≤ c + 5 →
    3*b < deficit a b c → a + 32*b + 4096*c ∈ todo → SpanAt a b c

theorem upper_except {a b c : ℕ} {todo : List ℕ} (routes : Pay a todo)
    (close : Close a todo)
    (h : Strict a b c) (ha : a≤24) (hu : b≤34)
    (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
    GridSpan a b c (expected a b c) := by
  let cap := Upper a b - 1
  have hh := h.upper
  have hcap : c ≤ cap := by unfold cap; omega
  have htop := strict_plateauTop_of_cap h hcap (by unfold cap; omega)
  obtain ⟨hct,_,hr,_⟩ := plateauTop_spec h hcap
  let t := plateauTop a b (expected a b c) cap
  apply grid_from_plateauTop h hcap
  by_cases hh₁ : easy a b t = true
  · exact complex_of_grid (easy_grid htop hh₁)
  have hr' := expected_pos_lt_product h
  have he : a*b-deficit a b c=expected a b c := by unfold deficit; omega
  have heq : t = top a b (deficit a b c) := by
    unfold top
    rw [he]
    rfl
  have hmem := mem_needed h.ordered₁ hu hd (deficit_le h hc)
    (c:=t) (by change c ≤ t at hct; unfold L at hc; omega) heq
    ((rank_eq a b t).trans (hr.trans he.symm)) (Bool.eq_false_iff.mpr hh₁)
  rcases routes hmem with hs | ht
  case inr =>
    apply close htop hu _ _ ht
    · change c ≤ t at hct
      omega
    · unfold deficit
      rw [hr]
      exact hd
  have hg := grid_of_routed hs
  rw [show (a+32*b+4096*t)%32=a by omega,
      show (a+32*b+4096*t)/32%128=b by omega,
      show (a+32*b+4096*t)/4096=t by omega] at hg
  exact complex_of_grid hg


#print axioms upper_except
end RectangularH3.SplitBatch27.Narrow
