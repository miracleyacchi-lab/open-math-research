import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile1
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨7+j.val, by omega⟩
private def qds : Array Nat := #[0x394f2cac35f93a9c3ad63d4c385838e83c013a052509330934da2d0c3fa83c28338c31a63b1333dc2fc13aeb30d6320e30ec35052d65390d3cdb36d03a8437ae39ab27d52d1b3eee31ef2c0035f03469341e398e398d37a831b3320f37a22fdb38372fce3a09358934f83f1c2de92fb6306e,0x30352ed32eb136a8330937a73352348f390138fa21d82c972cf3281933ab323433f52b1f30b434942f5e35282d1d2b2a2b6c32ed2a37328337fc36e6323d327c2f4325342c04323a27a12733344f30e83195323034ac349029a62e0231ec2cae33d3303b2d292acf30373bed28f22c852f9f,0x2b4d2aef2a9628fe30cb332e32e02d30314a2ba21bcb28c8274b24db2f922c9b2cc129f62c8c2c6c2acb2e62270e287a25bf2cf5250829ca30f42a832dc82b5530f31e1d279a2fb724a226312a462d772cac2ce22cbe2e81221c2b052d9926822d32247b2d8b297627eb32ca26ff255a2c05,0x311632442f11325936e536a7374e323a36c03a512025313b31b527da3585355233d429bf341731652ff236be2b132f52299434ef295d323f36a832b2361e3860377224472f1236a12d3e292f2fa5312f321236c9325d39362cb02e7732bb288d30d02c2a37082cda2bc53e962ad22d6835e0,0x3574344633e933093d223ddf3a2235db3a4c39222247302032f82aea37ad37a939f0318d31b034a32f9f362230c82e5a2b4137e72b4b36783b2a37a8383137b035ce26882c283a712c982e883708376a32a636e23836375e2c1a30c13745342f372a2dc134f5339d31d93de02d342e843474,0x2f012a8d2f9c318930f3301d2f623001336b32b22161259b2d3325de32ae2b1034ef2a1532a5304e282a33ed2dcd2b5e24b0321b26a12fee35ea30cd2ca33109304a2212274c35b12c14287032602ba82f7f319630d53069283e2a36338d2b362d592b5b2c332b972edd3c3429422bc42c3c,0x2fdf2ecf345230f6363d38f12d8933d3366c384c235a2a063157283c31ea312737622fc53226322427f438772a2a2c5929f02f7627c635f73820338134b92ee23374265d2b0237772ba327912ecb2ce932bf387d327e36e228702f552f302bb131322c8234562dab30d63d9d2a52287e2eed]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark377Physical1422 (markRow j) k) =
      (res (row i) k : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => left (row i)) c (fun i => res (row i)) q word words_read
    (fun i => raw_fit (row i))
    (fun i => res_bound (row i))
    (by
      intro i j
      have hq : q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) j
      change _ < 67108864
      omega)
    checked i k
  simpa only [c_physical] using e
#print axioms normalized
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile1
