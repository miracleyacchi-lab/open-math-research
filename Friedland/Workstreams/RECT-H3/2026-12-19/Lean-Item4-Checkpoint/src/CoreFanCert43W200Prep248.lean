import CoreFanCert43W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate43W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 17 2 13 (by decide)

private def unselectedCol (ij : Unselected149 17 9 × Fin 2) : Fin 16 :=
  (@finProdFinEquiv 8 2) (⟨ij.1.val.val-9, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 21) (Unselected149 17 9 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x23d082202206851c76df4a27709201cf10b221fc880b998b8e667992cfa0f5c0470483246f19acf7196202a1ffae86c7e81d4387eaa0de87936eaae91c984e8b21b4457ca5a2d228b296734421a0e1cf54f50b935c9b941937172d40f497003b4cdd9082400d30414cde8a6ec72848e2aaee9119bda40d88788d812762a22735b195be8164c79a9ff8993eaf6cfc160a9bdc2e9b01a5e4179bd382721b1c72f9ad58b7d981a2450a07747b6648eebc43f0deb81cb42ae2152c8eb4f4b8d288fd9b1ef9d26e68fc6cd1cdd8e2d61b562089432ab91ea6f75bd18971d3bd7a929c7cbc29d22600e9508125edc22eb325caa3c54e723c16edad5beb37cd21bbcb3b8488431c3f145fa8e7f6f407618719b8c5ff6f672141fed8b02eca9918060392c6df197b456fd2f306a2e891d2640fc04d0b58e25ccf2c720df8725c67e9028b, 16⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 5) (Fin 21) (ZMod 1009) := (⟨0x100000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000, 21⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 13) (Fin 17 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000, 34⟩ : CorePacked200).matrix i ((@finProdFinEquiv 17 2) j)
private def DR : Matrix (Fin 21) (Fin 21) (ZMod 1009) := (⟨0x10f51b0924409773207ab90a674c67c4547375c913d4cb9678be0ccfefcc85ba2deaceb63899487181a057c4d475603f973417e729e519a7f8693b1543db3f9e19daf0699ccd1c9548077b26d160e34b1f27e053d8cdd64f73f4cfd52ae6d641ea8d61e4d70ec139a99d02c747d86a63854578c06faa68d821f091adc4d83220cb6f76ec9ea0d904b3a18b2dd091cabbb5299eee358bccdacb880feaabf3cef85caddc880a185deef176612a19cf67bed349601a9a18dfdd55569b4807d1030b494e8aadfab8e335e7f63b885e4445f12b4aa342849d0ad7fec712a64db963064e9683f9d30d0a17f88eef405a54d2cc6c277050888b8778ceaacaccfaa1bd70a111329bb0a4ebeea1edc4d55b9311acebb5692b1819d286f35b2be6a94e0c93dc4838c7ec0827a3da93cb6562120d9a0ff2a1cf5fdb8671109a56d98cd8a559eee19a700254e482487f39bf8ee03e600c7f88193ce352a16bfea09182d421e73f51dab13e1748eb53168ac36526ec8a51528abccf6031150a09d0afea92b29269a6c98d3e4626c12534c50d4683b670cf09eed35f0f9c9caa9955d5ec5231b53df78e1268ac1ab1f43c1f4c58803862a49f422e0badb0377dd047d1cdfb235d4705b34572877157f5152e647bfd454a8059febe306f93ddebefa2ccb44e85d6e6c884f4eba7d5758974e19a6fb7fb7610f176fb3eac6e89af69e0af65dc180c6a54f0a1d4a52f77382f02d1c7800249f880625f89bb37e915d739b9e953524c18b206575079bed, 21⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 9) x y
abbrev D := target.map (Int.castRingHom (ZMod 1009))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem preconditions248 :
    (pivotLeft D e).det ≠ 0 ∧
    D*F = 0 ∧
    Function.Surjective U.mulVec ∧
    Function.Injective J.mulVec ∧
    U*J = 0 ∧
    Function.Injective F.mulVec := by
  have hpR : pivotLeft D e * DR = 1 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hp : (pivotLeft D e).det ≠ 0 := by
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨DR,hpR⟩)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hF : D*F = 0 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hU : Function.Surjective U.mulVec := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨UR,?_⟩
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hJ0 : U*J = 0 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hJ1 : JL*J = 1 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hJ : Function.Injective J.mulVec := by
    intro u v eq
    have hh := congrArg JL.mulVec eq
    simpa only [Matrix.mulVec_mulVec,hJ1,Matrix.one_mulVec] using hh
  have hFL : FL*F = 1 := by
    ext i j
    apply ZMod.val_injective
    revert i j
    decide +kernel
  have hFI : Function.Injective F.mulVec := by
    intro u v eq
    have hh := congrArg FL.mulVec eq
    simpa only [Matrix.mulVec_mulVec,hFL,Matrix.one_mulVec] using hh
  exact ⟨hp,hF,hU,hJ,hJ0,hFI⟩

#print axioms preconditions248
end RectangularH3.FortyEight.SmallWide.Certificate43W200
