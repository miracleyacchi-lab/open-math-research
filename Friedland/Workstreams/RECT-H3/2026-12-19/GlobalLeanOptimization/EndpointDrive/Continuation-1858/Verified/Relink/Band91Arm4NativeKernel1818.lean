import Band91Arm4NormData1818
import Band91ArmFast41858Physical
import Band91FreshPackedNormalizeR41858
namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def arm4PhysicalMatrix1818 : Matrix (Fin 24) (Fin 35) (ZMod 1009) := armPhysical1818 4
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem ArmFast41858OldWord : ∀ k : Fin 24, ArmFast41858Word k = wordArm41818 k := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem ArmFast41858NormPackOld : ∀ i : Fin 24,
    (∑ k : Fin 24, band91NormRead10_1858 allUArm4Words1818 i.val k.val * wordArm41818 k) =
      pack betaArm1818 (List.ofFn (fun v : Fin 35 => band91NormRead10_1858 allRArm4Words1818 i.val v.val)) +
        1009 * pack betaArm1818 (List.ofFn (fun v : Fin 35 => band91NormRead15_1858 allQArm4Words1818 i.val v.val)) := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem ArmFast41858FreeOld : (nArm41818).submatrix (fun f => arm4Index1818 (.inr f)) id = 1 := by
  have h : ∀ f g : Fin 11, nArm41818 (arm4Index1818 (.inr f)) g = (if f = g then 1 else 0 : ZMod 1009) := by decide +kernel
  ext f g
  simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply] using h f g
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem ArmFast41858PivOld : ∀ p q : Fin 24, (band91NormRead10_1858 allRArm4Words1818 p.val (arm4Index1818 (.inl q)).val : ZMod 1009) = (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) p q := by
  have h : ∀ p q : Fin 24, (band91NormRead10_1858 allRArm4Words1818 p.val (arm4Index1818 (.inl q)).val : ZMod 1009) = (if p = q then 1 else 0 : ZMod 1009) := by decide +kernel
  intro p q
  simpa only [Matrix.one_apply] using h p q
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem ArmFast41858RelOld : ∀ (p : Fin 24) (q : Fin 11), (band91NormRead10_1858 allRArm4Words1818 p.val (arm4Index1818 (.inr q)).val : ZMod 1009) = -nArm41818 (arm4Index1818 (.inl p)) q := by decide +kernel
attribute [local irreducible] armPhysical1818 nArm41818 arm4Index1818

theorem arm4_kernel_reconstruct1818 (x : Fin 35 → ZMod 1009)
    (hx : Matrix.mulVec arm4PhysicalMatrix1818 x = 0) :
    nArm41818.mulVec (fun f => x (arm4Index1818 (.inr f))) = x :=
  band91_fresh_reconstruct_of_rows1858 4 allUArm4Words1818 allRArm4Words1818 (nArm41818) (arm4Index1818)
    (band91_fresh_normalized_rows1858 4 allUArm4Words1818 allRArm4Words1818 allQArm4Words1818 wordArm41818
      (fun k => (ArmFast41858AllPackedReads k).trans (ArmFast41858OldWord k)) ArmFast41858NormPackOld)
    ArmFast41858FreeOld ArmFast41858PivOld ArmFast41858RelOld x hx
#print axioms arm4_kernel_reconstruct1818
end RectangularH3.LowDeficit.BAND
