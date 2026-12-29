import Mini812
namespace RectangularH3.Upper.Ridge.Fine.Mini
set_option Elab.async false
set_option maxHeartbeats 510000000
set_option maxRecDepth 175000
theorem partBook14J2 : search812 36 14 16 48 (cut 14 - 1) 48 (cut 14 - 1)=true := by decide +kernel
#print axioms partBook14J2
end RectangularH3.Upper.Ridge.Fine.Mini
