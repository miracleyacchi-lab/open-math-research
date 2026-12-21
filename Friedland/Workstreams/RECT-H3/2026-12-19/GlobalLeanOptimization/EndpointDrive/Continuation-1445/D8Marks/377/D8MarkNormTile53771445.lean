import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile5
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨35+j.val, by omega⟩
private def qds : Array Nat := #[0x37d6365b3976366639cd3d2c3774398d39a5387326703315368f2b37384d394b3a5b33b53998368e2d243b882e712fd0309f39532edf35584258380434633a2a3d6e28842edd3c9a30f52d0d3836374733d9390a39263b8f2a9632533b182ff2365b2fb4377c3436345f444f2c732f2f3631,0x3701356f368839be37183b6735a5316f3bac3b9c235f306431892eaa3bb5356138912ddf32d934232eee393d2dca2fd62baa330e2bd734c13f1e35ad3354373f3c7028282fa13b112f282b52329132e733b7342c37e33c382bc632433a632e2834d32f5833a232e831b5432e2e023155317e,0x343e3368347832fa3414386b357030c537d2359e1ed92fd02f302ec1374534bf32b12e8534e12f652b6835b12be22bc32943309529282fe53a1b32f832cc37af381223c929f73414290d2af835fe3636327732e0353739532c062ea735d22c6b34822a95327632ba30a83de62a352c5f2e0f,0x2f802e2133f03201370134d6318934ac370130a521eb252d328a242a39053492346e2d0634153183292133922ae82e152a4933652ccb32bf37bc312c302231f0377922332c3d38762e602701336f2cf22e4e31ed3137310b252c2bd5348b2cca2b122893308a2dca2d473ba42a2828e62d9a,0x2934241527072df12a7b31ee308e2bb12e952c1e1a6027622b6e202330382a2229ed244d28222b1f27fe2f8126b22530244c2c842530273431d32d9a2be62ce92b821f5724512d042462236a29a7292c29b5293c2dd32e5b2733281f303a24ea2e7f2bb92a1e247f2532331924f0289a2c5f,0x3187326c377531be36d63aaa3268330b363c37e62439297b2f172dac341a2ea137c52e5131212fcd267f358a2d1929bd2b2b302628dc2e9c391737a730c82f3e35f22798266237402ba42d7836ef3296340e36c8369a367827bf31aa34c52e2e32b42ad1313e2df732083cf128f32a3132d4,0x2c2d2b432d9d2f5b2fab2e102c0331892fbd32ab1e662bfd2ac5271b30cf323e2ede27d72f642ee42ac931222bbb2ad827342dc325d72da233322d8f2c102dbd2d312444275e33842c8125102b472b772c6a28942dbc2f6026c92ac23021273a2e042b0428f32c4e2ac934a9235d266f2a40]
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
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile5
