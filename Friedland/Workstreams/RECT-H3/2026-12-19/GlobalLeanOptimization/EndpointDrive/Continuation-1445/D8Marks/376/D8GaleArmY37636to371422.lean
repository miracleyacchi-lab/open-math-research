import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 1) : Fin 37 := ⟨36+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0xc170b1cff28929af5add323edbe227ae5f9bcc1fad09e7d764e2bcefe1286d2b0e8c00984ac0565aa0b60ea7ed73a4ac1b9ee012a9e64ae625b964299d6e1de9a46b4de8e323d]
private def qw : Array Nat := #[0x56b07ac08b90966077708010b2b09cf095a0c32084b0b0c098804970958073107aa072908370895052f0a12067b086c06cc0a1c07170a9806be0a06062b05ac094c052606970a3b09a2079a081f06c008b4088a09fd0a340939077c065f092004940c7b090e0936066d09af05380c2308d2]
def armY376Result36to371422 (a : Fin 1) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 1) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 1, (∑ i, xn 376 i * nWord1422 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY376Result36to371422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y376_physical36to371422 (a : Fin 1) :
    ∀ k, (∑ i, (x 376 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY376Result36to371422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY376Result36to371422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_y376_physical36to371422
end RectangularH3.Case3aD8Gale
