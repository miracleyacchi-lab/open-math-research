import CoreFanCert23W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate23W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 14 1 5 (by decide)

private def unselectedCol (ij : Unselected149 14 8 × Fin 3) : Fin 18 :=
  (@finProdFinEquiv 6 3) (⟨ij.1.val.val-8, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 26) (Unselected149 14 8 × Fin 3) (ZMod 1009) :=
  fun i j => (⟨0xb10162ca1801d28b00b7c22f746b6756ef3a9df0583b1adc5db2aa108a71c5226a7362f9453e7f1c5c54ba4d1d85b46c3f089bd146c84f5a568dd7e47cce05cea9594b307ec52826dcc1a31f34208594dcfea73a0ba146f09281ccb8310ec12e9172b10ae48b97acd84cb867daecdd6cedbc1667327de01c4811fceea0058ad4854fcf5d54198e25c92acbb609a6f83027df068625ad368212b6e5fa5f02625a2af39c5e0fdafd7146f8e4c266204322319d2f83c4765e629a03f89da3a0eb8919833717b1e5e08b25b03804a25fce0a33ecc709a90d07cf47ee4bd5b283f82c29c3805bf80a6f81cc0ac2d8e291f7e24324080051308db43305c21df51831eb62cf61105b67a6f5ab5a03549fc64f7e8223d9a48a1f04420ad436f651d708ad0bb45d78a20d28c387bc9bdb9dc3ecd284dd338587a866331b459a804cbf9480ec0ba24ae6705ee37d691d8e94b89f5eef26a34f863a21e1f3a12b86d29ab9b01479e80dd988d5bd0241e653c69f0c4091f6a663e2a815b58641df3fc1ce415f222f6eff5ac1b6671de33090581bf3ceca0ab90d8f, 18⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 8) (Fin 26) (ZMod 1009) := (⟨0x40000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000, 26⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 5) (Fin 14 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x40000000000000000000000000000000000001000000000000000000000000000000000000040000000000000000000000000000000000001000000000000000000000000000000000000040000000000000000000000, 14⟩ : CorePacked200).matrix i ((@finProdFinEquiv 14 1) j)
private def DR : Matrix (Fin 9) (Fin 9) (ZMod 1009) := (⟨0xe78b5d9f9c6876da8b5c4ead9e026762f2f8596ecbb0956964c70ea88ca56656f464eb9099d15a5ca078c71eeb291ecdf32e3a387d3ad2548eb8b52ca686f960e87881c51dc2ea9e9f08722115b1920a7a866e516fabc62bc590ee2e69db51c257e33cbd9f, 9⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 8) x y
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
end RectangularH3.FortyEight.SmallWide.Certificate23W200
