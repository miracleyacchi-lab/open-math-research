import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile6
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨42+j.val, by omega⟩
private def qds : Array Nat := #[0x2f9b2fd12af330102de7302429e5270b30a72929266b2d2022f432f42c03295426922900297129f2279e2c8425ad241026fc2b1b2c3a2b8622912b2d2a0f285128092a792c532741276334662f1e2c28304120b92a11224126dc28a92a012cfb25c12c1f2da22ec927c12da62b6721cd2d66,0x324e363532c03b722dd132bb39612e4e35ed30132f0031ac2db93a0e2e3e344629b92c7a2a352b7d2b6d368d30282c0431e23812349f2fa129712d0f33bb2e352732333638792cb12d56350e36a6328e363c29f735602f2031663570346a2f352f0637c5355733902d5435212e7025d53591,0x28ba2b2426cb2bb01f1c25f9288c275b268423461e0926741fa8285c218a2b431cf621fe23e022b11fd92789243d221e23b62a21247423e820f1239e266b229c233d25be2aaf1c5221462d1c2812252c26d11bfd2613209f274f26e7278c278e248b2ad929302b4521e325591d711ef92932,0x37a03c47302539673281395d30f72da433422f582f7e31bb2baf36552c4836a22cb32a3b2e5a30812a463a0730fc2e63307a356531913019273a32b1311632422c60339635cb26902d1d38fa359f330f39c9279535132e0f33f63315319c35bc2b4238fb38ac37302ac333d92eb42d463394,0x306e34d631073bd22ffa392335f02e3434c630402bdb35e72eda39382d6c35402b4930ba2f0e2c7d27ac337133982e2c30b834a032bd3389276d2fdd327c31eb276e2ef332df2d0327f232412eaf2db73589261635142d53314a369631002edf2d8d395e329d364028e030bd2bc625982f0a,0x300c33f031383a522d7237b7316b2d1735f52e7f2bea2ee82cb835092809325929bf2c8c2d4d27de27ba32922eb52c5f2f4036312aeb2e4e268c2e0a2fea2e0e29c333a22f982b812aa9366c2f582c8137eb245235022a4b2f03311731242ac1273336812ce533e42afb2dfa2c8523c53020,0x2b0033ae318c35822a062f612c512c262e412c372c542d8c27b42d822a5a2f06258522a92608294e22d12e9d26f72ac030272f2f2bd929cf211727992f3e2c3025ef332b32f127e2274b2f3e2eff2c352e532a50313f27f52b1d2c522d2d2b6d27e930012ebd2e2228a030022a4d206631e6]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark375Physical1422 (markRow j) k) =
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
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile6
