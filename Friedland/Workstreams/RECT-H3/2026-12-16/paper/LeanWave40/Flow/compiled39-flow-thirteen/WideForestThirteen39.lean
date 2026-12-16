import WideForestFlowStep39
import WideForestMany39
import EchoForestRedeem39
import EchoForestPrime39
import EchoForestTerminal39
import WideForestA13J2Q2839
import WideForestA13J2Q2939

/-! Certified pairs of adjacent denominators supply all parities, not
only multiples of the two seed lengths. -/
namespace RectangularH3.Wide29.Forest39.Flow
open Raster
theorem line13 : ∀ q, 32≤q → Scaled 13 q (2*q+1) 1 (q-11) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 11 2 28 := A13J2Q28.checked.redeem rfl rfl rfl
  have g : Progression 11 2 29 := A13J2Q29.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line13



variable {b c δ : ℕ}

/-- At the two smallest widths all four columns of the budget are
used. From 29 onward the optimal number of packets is permitted. -/
theorem unit13 (H : Strict 13 b c) (hb : 27≤b)
    (he : deficit 13 b c=2*(b+11)+1) :
    GridSpan 13 b c (expected 13 b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual (s:=11) (j:=2) H (by decide) he
  change expected 13 b c+2*11+1=11*b at hr
  change (2*(b+11)+1)*c≤expected 13 b c*(b+11) at hv
  change expected 13 b c*(b+11)<(2*(b+11)+1+1)*c+(b+11) at hx
  have hc : 128≤c := by
    by_contra! y
    have z := Nat.mul_le_mul_left (2*(b+11)+1+1) (show c≤128 by omega)
    have w := Nat.mul_le_mul_right (b+11) (show 274≤expected 13 b c by omega)
    omega
  by_cases h : 29≤b
  · exact one (s:=11) (j:=2) (k:=4) H (by decide) (by decide) he
      (show 2≤32 by decide) hc (by omega) line13
  have pay : c≤4*(b+11) ∧ 2*c+4≤expected 13 b c := by
    rcases (show b=27 ∨ b=28 by omega) with e|e <;> subst b <;> omega
  exact assigned (s:=11) (j:=2) (n:=4) (by decide) (by decide) hr
    (show 2≤32 by decide) (by omega) le_rfl (by rw [Nat.one_mul]) hc pay.1 pay.2
    (fun q hq _ => line13 q hq)

/-- Every offset through the double-width boundary, with no chart,
residue, parity, rank or divisibility input. -/
theorem band13 (H : Strict 13 b c) (he : deficit 13 b c=2*(b+11)+δ)
    (hd : 1≤δ) (hu : δ≤22) (hb : 6292≤b) :
    GridSpan 13 b c (expected 13 b c) :=
  Many.all_layers (s:=11) (j:=2) H (by decide) (by decide) he hd hu
    (show 2≤32 by decide) (by omega) (show 1≤2 by decide) (by decide) hb line13 line13

#print axioms unit13
#print axioms band13
end RectangularH3.Wide29.Forest39.Flow
