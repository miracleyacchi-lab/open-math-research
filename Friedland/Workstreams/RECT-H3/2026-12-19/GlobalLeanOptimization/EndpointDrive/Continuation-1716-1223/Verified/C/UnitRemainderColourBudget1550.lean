import AxisGraphGaleColourCounts1338
import UnitRemainderNativeCounts1630

namespace RectangularH3.AxisGraph
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false

/-- A q=1 residue period of V24 §6.79 using actual multicolour Gale slots.
All colours contain 1 modulo k marks. For k≥3 and s≥2, the balanced
colour sizes are controlled by m≥k+3. The inequality version also
allows additional integer slots in the actual ambient pair space. -/
theorem unit_remainder_colour_budget1550 {a b m s k : ℕ}
    (ha : 4≤a) (hk : 3≤k) (hs : 2≤s) (hm : k+3≤m) (hsm : s≤m)
    (htb : k*m+1≤b) (he : s*(k*m+1)≤L a b+k*s) :
    MultiColourBudget1338 a b (k*s) (k*m+1) k := by
  obtain ⟨n,D,hn,hslots,hroom,hbase,hbudget⟩ :=
    unit_remainder_native_counts1630 ha hk hs hm hsm htb he
  exact multi_colour_budget_of_counts1338 n D hn hslots hroom hbase hbudget

#print axioms unit_remainder_colour_budget1550
end
end RectangularH3.AxisGraph
