import Window793
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 320000000
set_option maxRecDepth 180000
theorem batch794 : (List.range 11).all (fun i=>book793 (8+i))=true := by decide +kernel
#print axioms batch794
end RectangularH3.Upper.Ridge.Fine
