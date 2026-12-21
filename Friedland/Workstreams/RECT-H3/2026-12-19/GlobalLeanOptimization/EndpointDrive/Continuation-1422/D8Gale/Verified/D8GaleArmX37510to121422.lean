import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 2) : Fin 12 := ⟨10+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x1e85ead59f025b7f2d03b89be681a6faf75dd9631e8d89a8127776303095e0bc0417541ddf5fbadac82c66933f431230c11d907c43d6b1e02edd45030f8ea479d79458eb8b12483,0x3b5812ea5d29ddb34b15ac69809f359719c752ca86bcc105c620e68e4c04b7aab1a3d7a32a81f002a3312305120e900400000000000000000000000000000000000000000000000]
private def qw : Array Nat := #[0xe34129f0e1b0f2f155f1488134714a0143a14d7113412311207143e11401349124d126d11691048134f14930f150edd09f8132515090d310b340e63120b10a6104110660c84138712290bd8127d0d4410c0103d0c54107e118710d5126913a5115b0f6309ae135d106f0b190e570e8411e2,0x0]
def armX375Result10to121422 (a : Fin 2) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 2) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 2, (∑ j, yn 375 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX375Result10to121422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x375_physical10to121422 (a : Fin 2) :
    ∀ k, (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX375Result10to121422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX375Result10to121422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x375_physical10to121422
end RectangularH3.Case3aD8Gale
