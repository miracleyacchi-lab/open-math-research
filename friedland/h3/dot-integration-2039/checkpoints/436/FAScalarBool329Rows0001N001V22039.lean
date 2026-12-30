import FAV24ScalarGroupTableV22039
open RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable
namespace FAScalarBool329Rows0001N0012039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def donors : Array Donor := #[⟨1,7,#[⟨3,3,0,0,0,0⟩,⟨2,2,0,0,0,0⟩,⟨2,2,0,0,0,0⟩]⟩,⟨2,8,#[⟨4,4,0,0,0,0⟩,⟨4,4,0,2,0,1⟩]⟩,⟨2,8,#[⟨3,3,0,0,0,0⟩,⟨5,4,1,5,0,1⟩]⟩,⟨2,8,#[⟨3,3,0,0,0,0⟩,⟨5,5,0,0,1,1⟩]⟩,⟨2,8,#[⟨5,3,2,8,1,2⟩,⟨3,3,0,1,0,1⟩]⟩,⟨2,8,#[⟨4,4,0,0,1,1⟩,⟨4,3,1,1,1,2⟩]⟩,⟨2,8,#[⟨4,4,0,0,1,1⟩,⟨4,4,0,0,2,2⟩]⟩,⟨2,8,#[⟨4,4,0,0,2,2⟩,⟨4,4,0,2,1,2⟩]⟩,⟨2,8,#[⟨4,4,0,0,2,2⟩,⟨4,3,1,3,1,2⟩]⟩,⟨2,8,#[⟨5,5,0,0,1,1⟩,⟨3,3,0,0,1,1⟩]⟩,⟨2,8,#[⟨4,4,0,0,1,1⟩,⟨4,3,1,1,0,1⟩]⟩,⟨1,8,#[⟨2,2,0,0,0,0⟩,⟨2,2,0,0,1,1⟩,⟨2,2,0,0,1,1⟩,⟨2,2,0,0,1,1⟩]⟩]
def rows : Array RectangularH3.FA2039S.ScalarPacketTable2039.Row := #[⟨13,14,32,103,3,#[0,1,2,3,4,5,6,7,8,9,10,3,11],#[2,2,2,1,2,2,2,2,2,2,2,2,2]⟩]
theorem all_checked : ∀i:Fin 1, Row.check donors (rows[i.val]!) = true := by decide +kernel
theorem all_valid : ∀i:Fin 1, Row.valid donors (rows[i.val]!) := fun i=>Row.check_sound donors (rows[i.val]!) (all_checked i)
#print axioms all_checked
#print axioms all_valid
end FAScalarBool329Rows0001N0012039
