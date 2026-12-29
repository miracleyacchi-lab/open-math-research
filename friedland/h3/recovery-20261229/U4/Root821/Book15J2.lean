import Mini812
namespace RectangularH3.Upper.Ridge.Fine.Mini
set_option Elab.async false
set_option maxHeartbeats 510000000
set_option maxRecDepth 175000
theorem partBook15J2 : search812 36 15 17 48 (cut 15 - 1) 48 (cut 15 - 1)=true := by decide +kernel
#print axioms partBook15J2
end RectangularH3.Upper.Ridge.Fine.Mini
