import Strip83300
import Strip83301
import Strip83302
import Strip83303
import Strip83304
import Strip83305
import Strip83306
import Strip83307
import Strip83308
import Strip83309
import Strip83310
namespace RectangularH3.Upper.Ridge.Fine.Mini.Band
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 165000
theorem full837 (n:Nat) (hn:n<11) : cases n=true := by
  by_cases p0:n=0
  · rw [p0];exact strip00
  by_cases p1:n=1
  · rw [p1];exact strip01
  by_cases p2:n=2
  · rw [p2];exact strip02
  by_cases p3:n=3
  · rw [p3];exact strip03
  by_cases p4:n=4
  · rw [p4];exact strip04
  by_cases p5:n=5
  · rw [p5];exact strip05
  by_cases p6:n=6
  · rw [p6];exact strip06
  by_cases p7:n=7
  · rw [p7];exact strip07
  by_cases p8:n=8
  · rw [p8];exact strip08
  by_cases p9:n=9
  · rw [p9];exact strip09
  by_cases p10:n=10
  · rw [p10];exact strip10
  omega
#print axioms full837
end RectangularH3.Upper.Ridge.Fine.Mini.Band
