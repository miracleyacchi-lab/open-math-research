import Windows762
namespace RectangularH3.Upper.Ridge.Windows
set_option Elab.async false
set_option maxHeartbeats 320000000
set_option maxRecDepth 180000
theorem rest764 : (List.range 83).all (fun i=>sheet (28+i))=true := by decide +kernel
#print axioms rest764
end RectangularH3.Upper.Ridge.Windows
