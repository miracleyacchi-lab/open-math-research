import Band91Arm0NativeKernel1818

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

def donor91YCached1818 (j : Fin 13) : Nat := (#[ 1, 780, 635, 255, 645, 868, 361, 877, 167, 37, 9, 222, 181 ] : Array Nat)[j.val]!

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem donor91Y_exact1818 : ∀ j : Fin 13, armCoordYN1818 donor91win0 j = donor91YCached1818 j := by
  decide +kernel

def donor91ArmRow0Cached1818 (v : Fin 35) : Nat :=
    (∑ j : Fin 13, donor91YCached1818 j * pairNat1818 (1 : Fin 13) j v) % 1009

theorem donor91ArmRow0_cache_eq1818 (v : Fin 35) :
    armRawNat1818 donor91win0 0 v = donor91ArmRow0Cached1818 v := by
  unfold armRawNat1818 donor91ArmRow0Cached1818
  simp only [show (0 : Fin 24).val < 12 from by decide, dite_true]
  simp only [donor91Y_exact1818]
  rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem donor91ArmRow0_packed_literal1818 :
    pack betaArm1818 (List.ofFn donor91ArmRow0Cached1818) = 0xdec00050400000c0001de80007f40000760001b30000e180009900005b000020900005280000640007160001a70000000000edc000224000307000038800003000066a0003ec000063800028c0004ea00020a00017f8000b5800068a0000960001af0000ba00003860000dc := by
  decide +kernel

theorem donor91ArmRow0_physical_packed1818 :
    pack betaArm1818 (List.ofFn (armRawNat1818 donor91win0 0)) = 0xdec00050400000c0001de80007f40000760001b30000e180009900005b000020900005280000640007160001a70000000000edc000224000307000038800003000066a0003ec000063800028c0004ea00020a00017f8000b5800068a0000960001af0000ba00003860000dc :=
  (congrArg (fun f : Fin 35 → Nat => pack betaArm1818 (List.ofFn f))
    (funext donor91ArmRow0_cache_eq1818)).trans donor91ArmRow0_packed_literal1818

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem window0_c00_cached1818 :
    (∑ k : Fin 35, (donor91ArmRow0Cached1818 k : ZMod 1009) *
      ((578 : ZMod 1009) * nArm01818 k 0)) = 966 := by
  decide +kernel

/-- An actual coefficient of the first compressed window, using literal
donor 91's same y coordinates and the true first arm0 slice weight. -/
theorem window0_c00_physical1818 :
    (∑ k : Fin 35, armPhysical1818 donor91win0 0 k *
      ((raw91seed1.bandWeight 0 0 : ZMod 1009) * nArm01818 k 0)) = 966 := by
  have hc (k : Fin 35) :
      armPhysical1818 donor91win0 0 k = (donor91ArmRow0Cached1818 k : ZMod 1009) :=
    (armRawNat_cast1818 donor91win0 0 k).symm.trans
      (congrArg (fun n : Nat => (n : ZMod 1009)) (donor91ArmRow0_cache_eq1818 k))
  have hw : (raw91seed1.bandWeight 0 0 : ZMod 1009) = (578 : ZMod 1009) :=
    congrArg (fun n : Nat => (n : ZMod 1009)) donor91win0_weights_exact1741.1
  exact (Finset.sum_congr rfl (fun k _ =>
    congrArg₂ (fun a w : ZMod 1009 => a * (w * nArm01818 k 0)) (hc k) hw)).trans
    window0_c00_cached1818

#print axioms donor91Y_exact1818
#print axioms donor91ArmRow0_physical_packed1818
#print axioms window0_c00_physical1818
end RectangularH3.LowDeficit.BAND
