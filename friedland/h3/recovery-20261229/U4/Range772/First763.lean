import Windows762
namespace RectangularH3.Upper.Ridge.Windows
set_option Elab.async false
set_option maxHeartbeats 320000000
set_option maxRecDepth 180000
theorem first763 : (List.range 5).all (fun i=>sheet (23+i))=true := by decide +kernel
#print axioms first763
end RectangularH3.Upper.Ridge.Windows
