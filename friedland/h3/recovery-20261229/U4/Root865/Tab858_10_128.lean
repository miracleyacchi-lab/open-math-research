import Pilot857
namespace RectangularH3.Upper.Ridge.Fine.Mini.Flight
set_option Elab.async false
set_option maxHeartbeats 710000000
set_option maxRecDepth 160000
theorem ok10_128 : piece 10 128 3=true := by decide +kernel
#print axioms ok10_128
end RectangularH3.Upper.Ridge.Fine.Mini.Flight
