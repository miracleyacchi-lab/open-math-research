import Mini812
namespace RectangularH3.Upper.Ridge.Fine.Mini
set_option Elab.async false
set_option maxHeartbeats 510000000
set_option maxRecDepth 175000
theorem partBook13J2 : search812 36 13 15 48 (cut 13 - 1) 48 (cut 13 - 1)=true := by decide +kernel
#print axioms partBook13J2
end RectangularH3.Upper.Ridge.Fine.Mini
