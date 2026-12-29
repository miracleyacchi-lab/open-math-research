import Bands25
import Bands30
import Bands36
import Bands42
import Rare962
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
theorem windows : ∀a:ℕ,25≤a→a≤47→Window a (4*a) (440-4*a) := by
  intro k h k'
  interval_cases k
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31
  · exact band32
  · exact band33
  · exact band34
  · exact band35
  · exact band36
  · exact band37
  · exact band38
  · exact band39
  · exact band40
  · exact band41
  · exact band42
  · exact band43
  · exact band44
  · exact band45
  · exact band46
  · exact band47

theorem box_of_last (last:Need 27 193 433→False) : Box193 (Charge101.unmetBox Unified93.fc) :=
  rootBox windows (resolveAll last)
#print axioms windows
#print axioms box_of_last
end RectangularH3.Upper.Ridge.FC
