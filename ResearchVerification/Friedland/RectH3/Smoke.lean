import ResearchVerification.Friedland.RectH3.PrimeTrace

/-! Deliberately tiny executable regression checks for the trace checker.
These are not a proof of any admissible H3 format. -/
namespace ResearchVerification.Friedland.RectH3.Smoke

open PrimeTrace

def swapTable : Table 2 :=
  ofMatrix (fun i j => if i=j then 0 else 1)

def zeroTable : Table 2 :=
  ofMatrix (fun _ _ => 0)

theorem swapped_accepts : check 1009 swapTable [(0,1)] = true := by decide

theorem zero_rejects : check 1009 zeroTable [] = false := by decide

theorem unswapped_rejects : check 1009 swapTable [] = false := by decide

#print axioms swapped_accepts
#print axioms zero_rejects
#print axioms unswapped_rejects

end ResearchVerification.Friedland.RectH3.Smoke
