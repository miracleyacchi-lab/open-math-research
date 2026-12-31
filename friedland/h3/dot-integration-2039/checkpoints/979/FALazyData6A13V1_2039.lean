import FALazyProducer2039
open RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
namespace FALazyData6A13V1_2039
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
noncomputable def donors : Array RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.Donor := #[⟨1,7,#[⟨2,2,0,#[1]⟩,⟨2,2,0,#[1]⟩,⟨3,3,0,#[2]⟩]⟩,⟨2,8,#[⟨4,4,0,#[0,0]⟩,⟨4,4,0,#[0,2]⟩]⟩,⟨1,8,#[⟨3,3,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨3,3,0,#[2]⟩]⟩,⟨2,8,#[⟨5,5,0,#[0,0]⟩,⟨3,3,0,#[0,0]⟩]⟩,⟨1,7,#[⟨3,3,0,#[0]⟩,⟨2,2,0,#[1]⟩,⟨2,2,0,#[1]⟩]⟩,⟨1,8,#[⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩,⟨2,2,0,#[0]⟩]⟩,⟨2,8,#[⟨5,5,0,#[1,1]⟩,⟨3,3,0,#[1,1]⟩]⟩,⟨2,8,#[⟨3,3,0,#[1,1]⟩,⟨5,3,2,#[0,1,0,2]⟩]⟩,⟨1,8,#[⟨2,2,0,#[1]⟩,⟨2,2,0,#[2]⟩,⟨2,2,0,#[2]⟩,⟨2,2,0,#[2]⟩]⟩]
noncomputable def rows : Array FALazyRow2039 := #[⟨13,14,30,100,2,#[0,1,2,0,3,2,4,3,5,4,6,7,8],#[2,2,2,2,1,2,2,1,1,2,1,1,1]⟩]
def index : Array (Array Nat) := #[#[],#[0,0,0,0,0,0,0,0,1],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[]]
noncomputable def paid : GridPaidSoundChecker2039 PostDPFA2039 := faLazyColorPaid2039 donors (faLazyLookup2039 13 index rows)
#print axioms paid
end FALazyData6A13V1_2039
