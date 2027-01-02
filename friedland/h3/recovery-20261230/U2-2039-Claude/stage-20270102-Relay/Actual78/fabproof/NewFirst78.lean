import PlusResult
import U2V5_17_25
namespace RectangularH3.U2Jan.Advance78
open MultiFinite157
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 10000000
theorem new_first : GridSpan 5 17 25 48 :=
  Double.trimmed_grid (a:=5) (b:=17) (c:=25) (r:=48) (by decide) Trim.pass5_17_25
theorem first_old_remaining :
    Remaining 5 17 25 ∧ expected 5 17 25=48 ∧ GridSpan 5 17 25 (expected 5 17 25) :=
  ⟨MultiFinite157.first.1,by decide +kernel,new_first⟩
#print axioms new_first
#print axioms first_old_remaining
end RectangularH3.U2Jan.Advance78
