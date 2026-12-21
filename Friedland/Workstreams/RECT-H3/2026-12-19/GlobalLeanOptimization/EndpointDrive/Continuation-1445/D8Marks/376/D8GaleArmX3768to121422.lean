import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨8+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x1d94022bf4d1e87e9d6b69ab4bd011377e606c46c742457ea3cfbd3312a356b74cb17d60b27403e507e4c68014458acfde5ab362e66a06ce559e957d3a2dcfc09d67d5eba71f4db,0x842662aada04d5165eb8ce49a7ebe6ccd38ee33a98060aaec236619c975a445a3d2ee234535f548e52eb2828fad8b594285f4a8ad90b5d1508b8b3a27549fb72cc3974cdcf584d,0x10b5d686242c6de9fbaba03a1a13d0e1445ade007b6a1635ef250e44eb0d650651de72cdf5dddf32047688b435c3b90547aa282d276ef649a3f8e7cde8d1b090fb15f604424dc53,0x560cd47575053ae9b3a2d113bb07c14768b2272d856514302ac45ddbcf6d714b31e8a66f13d366678879afbe84b900400000000000000000000000000000000000000000000000]
private def qw : Array Nat := #[0x23971bda2469215220861d76244b22d11d3b1b20250c1d0d1e2e20e5233f1e231fbb1cf2250e26e3241926301ecd1a7e1e161c2a245a1fe41e2423ec229821c91db82174241220ea27a322e0239122741e2b25641ae9217320c81e871ec021f8221a22571edf1f17233021e021531ae21dca,0x255b1b991ee3291b1f861e8124472041246f20ec1f22236927f3223516e721371fe8202721091fd91b422189247e21ae24101e9c22ce1fae24a41cc21eec221e1d8b201827852062209721e31d8e23891f281d7a1f061cc720e22327251b223d1c10226323cf1cd31d1123801da822042468,0x103f12d4138e150916f1154916fa105815e316f2112314841493172c154812fe101d0f580ef310df172913400f520be20a241267115111100cba1377124414de1054139311e816c70ed70fae12ce104b14e00f030f5f12aa13710ef4143e15ea140b0f360b9f13620eeb0e37104d126a13f1,0x0]
def armX376Result8to121422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 376 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX376Result8to121422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x376_physical8to121422 (a : Fin 4) :
    ∀ k, (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX376Result8to121422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX376Result8to121422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x376_physical8to121422
end RectangularH3.Case3aD8Gale
