import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 2) : Fin 12 := ⟨0+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x320d2eeffbc38c1910c868cdb5113886f057df979472f53f57003c4e24abf4f67514f2878aca77b7d3d3283d409a19b6c02b216834ca86c0531c408c75a5ca17b00dd0d95e415b3,0x3ea9b9bdf8e3fad63ea00d71782e26b45ce03f9d5e54bc384085cade07c765fa15029b52359371b367f3beb57a4bcb0acabe4069b45cd39dbea779747445aabc6510bac7e5b9b1]
private def qw : Array Nat := #[0x236622071a0a1c7427ee2aa8230d2875234f288625b02af525342bb42f981ec929462922204c2831205224d6277a2de21ff327a726cb1f33206e2e6823452522267628a1232023b328f525d41e4a2374258f2b0229be25c825542a1c292026f4240f285f234425d723ba234a243828382ec7,0x1e3e1ef3245123a4276821b124de267f263b202128d9258a225e24b42ee021ef24d3216c26c124e31fa42ad723e923922261208c22a31eb72173288e2974262b25e6293f26061f252e7b2664246b27f024e5296728361ebd216020a722c4273b24f922c627672657257a21812aeb260f260f]
def armX375Result0to21422 (a : Fin 2) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 2) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 2, (∑ j, yn 375 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX375Result0to21422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x375_physical0to21422 (a : Fin 2) :
    ∀ k, (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX375Result0to21422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX375Result0to21422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x375_physical0to21422
end RectangularH3.Case3aD8Gale
