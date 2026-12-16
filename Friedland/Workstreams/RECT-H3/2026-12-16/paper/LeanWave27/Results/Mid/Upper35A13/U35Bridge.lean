import U35Coverage
import SplitGridBatch27
import MidSpareCritical
import PencilWideGate

/-! Endpoint reduction for the entire Upper35 region.  No unproved
geometric premise occurs in the simple branch; the remaining table
must supply typed split derivations, not numeric rank estimates. -/
namespace RectangularH3.SplitBatch27.Upper35
open Packet

theorem rank_eq (a b c : ℕ) : Atlas.rank a b c = expected a b c := by
  rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl

theorem simple_grid {a b c : ℕ} (h : Strict a b c) (he : simple a b c = true) :
    GridSpan a b c (expected a b c) := by
  simp only [simple,rank_eq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Nat.ble_eq,or_assoc,and_assoc] at he
  rcases he with h₁|h₂|h₃|⟨hev,hmin,hbudget⟩
  · exact Multi.Spare.grid_slice h (Or.inl h₁)
  · exact Multi.Spare.grid_slice h (Or.inr h₂)
  · exact Boundary.Matching.grid_of_cover h (Or.inl h₃)
  · have := h.first
    have := h.ordered₁
    have := h.ordered₂
    exact ShortPencil.Wide.grid_gate ⟨h.ordered₁,by omega,hev,hmin,hbudget⟩

theorem certify {a b c : ℕ} (routes : ∀ {z}, z ∈ required a → Routed z)
    (h : Strict a b c) (ha : a≤24) (hb : 35≤b) (hu : b≤64)
    (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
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
  have hmem := member hb hu hd (by unfold deficit; omega)
    (c:=t) (by change c ≤ t at hct; unfold L at hc; omega) heq
    ((rank_eq a b t).trans (hr.trans he.symm)) (Bool.eq_false_iff.mpr hh₁)
  have hg := grid_of_routed (routes hmem)
  rw [show (a+32*b+4096*t)%32=a by omega,
      show (a+32*b+4096*t)/32%128=b by omega,
      show (a+32*b+4096*t)/4096=t by omega] at hg
  exact hg

#print axioms simple_grid
#print axioms certify
end RectangularH3.SplitBatch27.Upper35
