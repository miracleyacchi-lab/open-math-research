import Fine774
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 320000000
set_option maxRecDepth 180000
theorem batch775 : (List.range 15).all (fun i=>sheet (8+i))=true := by decide +kernel
#print axioms batch775
end RectangularH3.Upper.Ridge.Fine
