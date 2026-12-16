import OddSmallResidue
import QuotientSound
import MixGF2Data6_11_43

/-! The exactly isolated small odd shortfall is checked with the usual
quotient/right-inverse certificate, not a brute-force list of triples. -/
namespace RectangularH3.Four
open QuotientBinary

theorem grid_6_11_43 : GridSpan 6 11 43 (expected 6 11 43) :=
  grid_of_factored_mix (D := Q6_11_43_red) (M := Q6_11_43_merged) (a := 6) (b := 11) (c := 43) (e := 17) (r := 49)
    (by decide) Q6_11_43_old Q6_11_43_parts Q6_11_43_mix Q6_11_43_proj

/-- After the already verified odd slack proof, the earlier arithmetic
classification leaves exactly the broad geometric gate. -/
theorem odd_second_of_broad
    (hwide : ∀ a b c m : ℕ, Strict a b c → 5 ≤ a →
      deficit a b c = L a b + 2 → a+b=2*m+1 → 9≤m → m+2≤b →
      (expected a b c-c)*(m-1)<c → GridSpan a b c (expected a b c))
    {a b c m : ℕ} (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b=2*m+1) :
    GridSpan a b c (expected a b c) := by
  by_cases hc : c≤(expected a b c-c)*(m-1)
  · exact odd_slack_grid h ha hE hab hc
  · have hC : (expected a b c-c)*(m-1)<c := lt_of_not_ge hc
    rcases broad_odd_switch_or_residue h ha hE hab hC with ⟨hm,hb⟩ | ⟨rfl,rfl,rfl⟩
    · exact hwide a b c m h ha hE hab hm hb hC
    · exact grid_6_11_43

#print axioms grid_6_11_43
#print axioms odd_second_of_broad
end RectangularH3.Four
