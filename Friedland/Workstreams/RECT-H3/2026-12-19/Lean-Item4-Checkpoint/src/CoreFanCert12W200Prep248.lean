import CoreFanCert12W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate12W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 12 2 9 (by decide)

private def unselectedCol (ij : Unselected149 12 7 × Fin 1) : Fin 5 :=
  (@finProdFinEquiv 5 1) (⟨ij.1.val.val-7, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 8) (Unselected149 12 7 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x2757feae3977a501fea6fdd0dcee9e66297e362a1e642df1461a8151f425436, 5⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 3) (Fin 8) (ZMod 1009) := (⟨0x4000000000000000000000100000000000000000000004000000000000, 8⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 9) (Fin 12 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x4000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000, 24⟩ : CorePacked200).matrix i ((@finProdFinEquiv 12 2) j)
private def DR : Matrix (Fin 15) (Fin 15) (ZMod 1009) := (⟨0x11084354dc671b188c25dc874997c7dc949f9c85323545de26fc3bcfbf493b7168d2876f2afa0075dec3b02618e5c9ed7c978e758841937796e72573712001e3d33048a7c034137ef26bb89d7b1e32e9e1e6a95c244c610f481a459067e5069712ca5235b97cd288c9431d384efbc2cac7a950596466676ed6d7cc565a80d2624ab747b4c428f7f6b87660083c8adeb993d87813502976af567b27978f04f9021b9aaa954533ef4fd85ca4020d2a864631bd07e829c28c21071185810da1033df5e6bad1395429c708430e342be026fec3d5459323ee80258c381641d5775f3561165cc70b8cd900f4ddde7b7bb89dc8ad2c81176d0401ffceeb6030261f6c78b637a3f2048908731e3868618b8c2d4dc6551b93a3ef5b819bf, 15⟩ : CorePacked200).matrix

abbrev U := unselectedCore157 (k := 7) x y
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
end RectangularH3.FortyEight.SmallWide.Certificate12W200
