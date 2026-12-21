import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨2+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x113e54baf701af685e43d367e5fa444b40245db7a390ec153dc12d228e921fb9898f8092fab93eafce4f93130e9a1101790d2cc61194727bbef6d62039c7fa613357bc04f06a21a,0x3de24d6d95e7a9d2ca5b6ca999e3d55d8a7485d1ea5dc25a88c6b30751558d1e98494c993ba5a9ba286a6353c6b17c5c602530872f65be310bf9709262cf3933813183124055503,0x2d46f562d5d0966ea9d2a3fe12fb2fd1d21d0b0a065638ce994190840da817a7f6e07de2f0a9dd1bbd6a347684846f51a85adf0285901d81c1e7b71eec08d249f9b8063eb81aef6,0x229c8cb19ba2d124c3722aa84da67b30993d062f7b76a9f3547174b9f5b1b7ecdd2a2bcfea9096e2ae3e8067de84e71362b4f6d74ee510a05691691f9a4bc07b9e8db1182259e45]
private def qw : Array Nat := #[0x271325bd2fdd29e32632224f23161ebd251a30b225cb27141caa244520d826082adc259c294624dc228522dd1d3325eb1f46288e267124772b6123d1288d23cd259923c4229421102545231b289b292e242f266a294424611dbb27ad1cd324572ae228cb29a81c57255e2aac1f712a312840,0x2ab3280224bb2977277a24711fc92cc5299626502c78265121cd273f2731227b18f627492449242827a4276c1ee030d021fc2b702aeb2c641e50253523e7266e202423f11e1d288127e42bca1e91225a28982acc1edb2b212270207a241e272c1eae21002deb20c5270025d01de22ae22aff,0x20e82b9524062671297a2114285d1f442221293f2b6a243e247e255b21f525b32230271028e726ac1b992a96239d230a2a7c273e252d26122235270824c725412d6a24222c92278e2882267d220427192b9d2464288927f6278627e0237225d7202c2d28254b1eca248d230b1a2d2ec31f1d,0x259727102b21236d25a123fd295e2459231c21f2270f1fce252a23061f8725ff22cc22322338293828d2232d21081ead26d52a712681218528362cf2241425a81e0d2385242c2736247a230a26362a6b2031244228c7239b2bf9246f28a31dca2ab72a2a2b252133203d269e257b2316278a]
def armX375Result2to61422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 375 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX375Result2to61422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x375_physical2to61422 (a : Fin 4) :
    ∀ k, (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX375Result2to61422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX375Result2to61422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x375_physical2to61422
end RectangularH3.Case3aD8Gale
