import FAV24ScalarGroupTableV22039
open RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable
namespace FAScalarBool329Rows0000N0012039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def donors : Array Donor := #[⟨1,7,#[⟨3,2,1,2,0,1⟩,⟨4,3,1,2,0,2⟩]⟩,⟨2,8,#[⟨5,5,0,0,1,1⟩,⟨3,3,0,0,2,2⟩]⟩,⟨2,8,#[⟨5,5,0,0,0,0⟩,⟨3,3,0,0,0,0⟩]⟩,⟨1,8,#[⟨3,3,0,0,0,0⟩,⟨2,2,0,0,0,0⟩,⟨3,3,0,0,2,2⟩]⟩,⟨1,7,#[⟨2,2,0,0,0,0⟩,⟨2,2,0,0,0,0⟩,⟨3,2,1,2,0,1⟩]⟩,⟨2,8,#[⟨5,4,1,2,1,2⟩,⟨3,3,0,1,0,1⟩]⟩,⟨1,8,#[⟨2,2,0,0,0,0⟩,⟨2,2,0,0,0,0⟩,⟨2,2,0,0,0,0⟩,⟨2,2,0,0,0,0⟩]⟩,⟨2,8,#[⟨3,3,0,0,2,2⟩,⟨5,4,1,6,0,1⟩]⟩,⟨2,8,#[⟨5,5,0,0,0,0⟩,⟨3,3,0,0,1,1⟩]⟩,⟨1,8,#[⟨3,3,0,0,2,2⟩,⟨2,2,0,0,2,2⟩,⟨3,2,1,2,0,1⟩]⟩]
def rows : Array RectangularH3.FA2039S.ScalarPacketTable2039.Row := #[⟨13,14,31,101,2,#[0,1,2,3,4,5,2,6,4,7,5,8,9],#[2,2,1,1,2,2,1,2,2,2,1,2,2]⟩]
theorem all_checked : ∀i:Fin 1, Row.check donors (rows[i.val]!) = true := by decide +kernel
theorem all_valid : ∀i:Fin 1, Row.valid donors (rows[i.val]!) := fun i=>Row.check_sound donors (rows[i.val]!) (all_checked i)
#print axioms all_checked
#print axioms all_valid
end FAScalarBool329Rows0000N0012039
