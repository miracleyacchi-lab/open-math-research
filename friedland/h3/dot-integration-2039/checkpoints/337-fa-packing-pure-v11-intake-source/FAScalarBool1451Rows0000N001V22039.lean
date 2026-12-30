import FAV24ScalarPacketTableV22039
open RectangularH3.FA2039S.ScalarPacketTable2039
namespace FAScalarBool1451Rows0000N0012039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
def donors : Array Donor := #[⟨2,7,#[],#[],7,1,1⟩,⟨3,8,#[],#[],8,0,3⟩,⟨3,8,#[],#[],8,1,4⟩,⟨2,8,#[3],#[],5,2,4⟩,⟨2,7,#[3],#[],4,1,1⟩,⟨3,8,#[],#[],8,0,6⟩,⟨3,8,#[],#[],8,3,32⟩,⟨2,8,#[3],#[],5,2,0⟩,⟨2,7,#[4,3],#[],0,0,0⟩,⟨3,8,#[],#[],8,3,22⟩,⟨3,8,#[],#[],8,1,7⟩,⟨3,8,#[],#[],8,0,2⟩,⟨2,8,#[3],#[],5,2,5⟩]
def rows : Array Row := #[⟨13,13,35,101,2,#[0,1,2,3,4,5,6,7,8,9,10,11,12],#[3,3,2,3,3,3,2,3,3,3,2,3,3]⟩]
theorem all_checked : ∀i:Fin 1, (rows[i.val]!).check donors = true := by decide +kernel
theorem all_valid : ∀i:Fin 1, (rows[i.val]!).valid donors := fun i=>Row.check_sound donors (rows[i.val]!) (all_checked i)
#print axioms all_checked
#print axioms all_valid
end FAScalarBool1451Rows0000N0012039
