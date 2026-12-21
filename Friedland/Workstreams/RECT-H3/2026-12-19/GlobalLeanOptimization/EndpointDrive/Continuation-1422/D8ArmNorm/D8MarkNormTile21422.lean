import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile2
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨14+j.val, by omega⟩
private def qds : Array Nat := #[0x3266390935af3df12d3333162e1d2f6130762d842e4f2e182c732bd92bba2f5f26a72a02289829bd253432f2259b2fe82e09349130fa33a429e22e5d2c742ffa28d635043184295728df3214310d312f3714260b34d72adb2f2a2c092f7b2b462e1736022f8a32912c24322d2b6723eb3292,0x317e36ca344038832ab937342f462e50361829832c002f902b212fbb2a542fc1281a28182a192c27283d352529eb2bc82e8833742ed830b328f4337330ff31892a9032a132f82adf2aef349931142d3f36132875339e2d3e2ee92e02302f34032c633332328e36cd2cb534152ce426463411,0x3bf3407637133f8b3496393e33b2350c3bc3374130213bc62dc53e463129382a3079314b32a834b8318239a330df324634303b483ab2344a2b0d3a33368a367f312d3a5236f6326231fb41303bd5383d3db62d563a07327c366d34e9394539cd37023f963ac73b6833ea39f8342e2b4c3f78,0x38ef41bc3c70438b353d3a0a3943359f3465367836d337563259343e2e253ac12c3d2d1f2f0d33d52b5e3bad301d3995338d361c37823a232c75360f38ba392a32bf39aa371930592f7e3eef361139453c082b033b92352536e331d03660351e362340543cf9390c33183a2c321729a63c89,0x327a35a3325236112b252dbf34292d5835432e5a27a02fb328f632872b6b2fa825962c2529b4293e29e4303d2ae82b802e2d34ee31032d6127ba2cd82fb42bca29b6346033a3278d2c7533bc31482df831b42737307a297a2a232b84303c2b1e2aae33502ead30e429e32dd12c1b25cd32bd,0x3c19461241e0451a37183c2f3ac13c78379737f435443b2f33523b7235eb401f2df0331937aa353d2f173f19344d378137fd3b0439db3b842e5535953b2d3a7133743d5e3dac2f45354044293936381f3f962a3a3e4533b73973389a392d3c04374740303ec8432938143b6c3527306e4050,0x2e4d30692f2c351b26e62be82c2d2b502e182d5f273a2fc7269e2d20255b2e3522fc25f328d627ac283a2ba2260a277c275f2dcb2c442b0824fb2a602e662dbd26922e252b812676254d338c2afb28eb2bbe25ea2d1626c1247d2a212b062d962c5e346e2c8830a1273a2e2b27b525cb3176]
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
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile2
