import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 1) : Fin 37 := ⟨36+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x38890326fb0897eee6d73cfbd8de0785e4aad9429eb0283fda5b654d9ebb94c574b76db387f06fe3ac164ae2b0cd55433b5263629335698830423ba47b928c87ad31799c25a249a]
private def qw : Array Nat := #[0xc0508640cb30f9109d10a3b0c2f0e9c0d2211420bcf0c1f0bd507cb0dc7096908970a340954087109b50bd1090b0ce806510bf409940b1b09c50b5d0bd809060ad10763077a0b830d9e0a1b0a750a0c0cdb08310cb50b930c1f09de08ad0a7407f50f6b08ed0baf07050b34099a0fc40d89]
def armY377Result36to371422 (a : Fin 1) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 1) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 1, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result36to371422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical36to371422 (a : Fin 1) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result36to371422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result36to371422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical36to371422
end RectangularH3.Case3aD8Gale
