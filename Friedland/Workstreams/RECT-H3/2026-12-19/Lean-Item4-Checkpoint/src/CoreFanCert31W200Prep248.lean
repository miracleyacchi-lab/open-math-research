import CoreFanCert31W200Raw
import CoreFanRosterGlue234
import SmallWideCoreStableBulk157

namespace RectangularH3.FortyEight.SmallWide.Certificate31W200
open Matrix
open RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev e := fanCanonicalPivot234 14 2 11 (by decide)

private def unselectedCol (ij : Unselected149 14 8 × Fin 1) : Fin 6 :=
  (@finProdFinEquiv 6 1) (⟨ij.1.val.val-8, by have h := ij.1.val.isLt; omega⟩,ij.2)

private def UR : Matrix (Fin 8) (Unselected149 14 8 × Fin 1) (ZMod 1009) :=
  fun i j => (⟨0x6dcb283daa63123a6fd88fae766c3ae25f70d8708090ee3d985bd530db894cf625b5c1d871dc05ecc7db8736b5, 6⟩ : CorePacked200).matrix i (unselectedCol j)
private def JL : Matrix (Fin 2) (Fin 8) (ZMod 1009) := (⟨0x40000000000000000000001000000000000000, 8⟩ : CorePacked200).matrix
private def FL : Matrix (Fin 11) (Fin 14 × Fin 2) (ZMod 1009) :=
  fun i j => (⟨0x400000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000, 28⟩ : CorePacked200).matrix i ((@finProdFinEquiv 14 2) j)
private def DR : Matrix (Fin 17) (Fin 17) (ZMod 1009) := (⟨0xbbbd6fbf8616e9c879c565c801f4144ec5edb3b07408dc683ac15fa3c2b8e1a6aab527e2d8a122858711bb6d2d1cc3d70a6c751ead972f594ed77b650236febf48b28dc7f3a2b9cba0d2b6f902d73ca14e75ca490aeeddd30aec6e94675814848ee444de6e2d3e71d09e044aa7d254436815d014f88244cd3e66bb05d8f4bf849e73a3f434945fde3006b4c68809cc9a99cb59455d20e86b8939f39b76102ae5544cce07fdc037c0833e1b151549eb141d42197e48495aadb999d28d9028261cdabf656ce91da9700e6d9c67d093e577ddef5e9824d7f3617cf0dbfe1412824e56f993053366c17a8f608ceb823792199c0880e8c97b0b5486045e6adf086e9e95349cbc4d759e9ec6591983977f8e5ad3dcf6c4e8bee163a0249178f4e6ab3167029274fb4e0ecd6b96782d75024e84d3d77c58d94dedaa633b8726c1cbf2850f32f2ad10c2b2c7f56b4d8d8c0cfdae3aa22c1e6f2ae67bcb3687b0d092fc14bd455377bc1264f4f6, 17⟩ : CorePacked200).matrix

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
end RectangularH3.FortyEight.SmallWide.Certificate31W200
