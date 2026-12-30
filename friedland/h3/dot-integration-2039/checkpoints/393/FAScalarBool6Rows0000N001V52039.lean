import FAV24ScalarColorCheckV52039
open RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
namespace FAScalarBool6Rows0000N0012039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def donors : Array Donor := #[⟨1,7,#[⟨2,2,0,#[1]⟩,⟨2,2,0,#[1]⟩,⟨3,3,0,#[2]⟩]⟩,⟨2,8,#[⟨4,4,0,#[0,0]⟩,⟨4,4,0,#[0,2]⟩]⟩,⟨1,8,#[⟨3,3,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨3,3,0,#[2]⟩]⟩,⟨2,8,#[⟨5,5,0,#[0,0]⟩,⟨3,3,0,#[0,0]⟩]⟩,⟨1,7,#[⟨3,3,0,#[0]⟩,⟨2,2,0,#[1]⟩,⟨2,2,0,#[1]⟩]⟩,⟨1,8,#[⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩]⟩,⟨2,8,#[⟨5,5,0,#[1,1]⟩,⟨3,3,0,#[1,1]⟩]⟩,⟨2,8,#[⟨3,3,0,#[1,1]⟩,⟨5,3,2,#[0,1,0,2]⟩]⟩,⟨1,8,#[⟨2,2,0,#[1]⟩,⟨2,2,0,#[2]⟩,⟨2,2,0,#[2]⟩,⟨2,2,0,#[2]⟩]⟩]
def rows : Array RectangularH3.FA2039S.ScalarPacketTable2039.Row := #[⟨13,14,30,100,2,#[0,1,2,0,3,2,4,3,5,4,6,7,8],#[2,2,2,2,1,2,2,1,1,2,1,1,1]⟩]
theorem all_checked : ∀i:Fin 1, Row.check donors (rows[i.val]!) = true := by decide +kernel
theorem all_valid : ∀i:Fin 1, Row.valid donors (rows[i.val]!) := fun i=>Row.check_sound donors (rows[i.val]!) (all_checked i)
#print axioms all_checked
#print axioms all_valid
end FAScalarBool6Rows0000N0012039
