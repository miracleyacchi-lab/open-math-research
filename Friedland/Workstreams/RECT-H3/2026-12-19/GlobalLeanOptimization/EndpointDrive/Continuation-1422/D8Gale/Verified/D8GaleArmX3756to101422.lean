import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨6+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x31c90c4283c970fb7c2354ddffc797aeefbda2076f870d6a9774acee2c41ce5c24eb0601c60d653f8f8edb730b689f33bb9a189b78980b974715b647edf2dbd2b9505ee742aed9e,0x110591097f5104236c92f55a4849544c7f26892d34bd78c71afadea6248ffd784ee14e4a0f7986ca1ffd7c5d82710d3a7f625642829901631ba3d216911763adc5d08c17a14390d,0xd049af7cbf44ce18d1d9f29a6a89a8d2cb83414cae990e7412391ea827041b209fc9cb343b21481c9f6b4089ba4a3002d66c471744fd985ce08580641d5ae9230fd77eed92470c,0x2dcb93adf4ba039a3c3d8e55af46309c502bc55585add09c63cbfde51fccac8a5ad2f0b810254f2ad2bcff6f655750a194f6aa1d9188cd2e01642f79ed364b7484789b417f4dbbb]
private def qw : Array Nat := #[0x1fa6293d23331fc624f92126270a29ee1f802581281c26512c262251297b27111d1c25f725e922d61fc42a942b6d2a22209420d127c7257b23e4263421d4225d28a522f329b82cc01cb22ab825351a24293d2809299a289b1f2d23f8288e247c223325df23362e2c2ab727402b8b2396232e,0x274627ed22ef279227a922f728002760298f1de922202757269028861a4e28eb258426242449223e27242c422bbf24cc229b2193271123801f9a206b2a9f25152638299523bc2596261029432b4520d420a5274522ca23ed27a51e741aa223cb2908224d2702286825f927861e252aac266d,0x275923f525c82cae21d91ed6305a2527234f24f129a7253c24e522f827ad213122ed277528172e3d293d262e24ff1e6823712491289824db2062273b294c258425f227fe24e023f52c39230e2a2428f7293121ec1cf628742543221b25b12403250826ce247824512744245e2931211623af,0x283a229c226930ea279b26172ca4270d2d7125a4269e2a5a2c0127501eee204f25c6227c28b3251b18e229d5229224aa268523e625b328e728ca223021a6289622d922b42c58267027af235726292bab20ac229c1b11279f28fb29e226e524b81fca2a0d2a3d263e22a728ea244829ef2d5f]
def armX375Result6to101422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 375 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX375Result6to101422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x375_physical6to101422 (a : Fin 4) :
    ∀ k, (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX375Result6to101422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX375Result6to101422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x375_physical6to101422
end RectangularH3.Case3aD8Gale
