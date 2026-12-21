import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 1) : Fin 37 := ⟨36+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x6c07edeb7dbd9f29ba24a35cbd8822ba93cc4a208b2bd6e3d626e543d2174af961122bb4dabed8f8ba1b248bc531371d900bddbca449f8779ba6b7db624f0c103b77bd4fd88c9d]
private def qw : Array Nat := #[0x643062c082808c3069e08dc0b0c08c908440b86089409050834046c094008bf071c07a50685074b05ce08f90640092e04d307e70677094e062b0808068c06620936048d06a60a4807f1097207fd06cf085c06c509490758095607c007d2094c05bf0a85083b086d0630098d06610b8207ec]
def armY375Result36to371422 (a : Fin 1) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 1) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 1, (∑ i, xn 375 i * nWord1422 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY375Result36to371422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y375_physical36to371422 (a : Fin 1) :
    ∀ k, (∑ i, (x 375 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY375Result36to371422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY375Result36to371422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_y375_physical36to371422
end RectangularH3.Case3aD8Gale
