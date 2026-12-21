import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile1
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨7+j.val, by omega⟩
private def qds : Array Nat := #[0x2ee939b5323940402bd835db2f8f2fd53454324c2dbd2f7227e630f4286333bd281d2c572af628c4298b34192fd12f742bf6343e2ef430e8283c31ea32e132402d0b333731af2f332ad534152f4f2ed138cc234d356d2c8a313d304230e02ac730dc39473055335c2d4332a92d4d20df30b8,0x2e0a33d42e5e38592ac5304a2b462a5333653060282330cd259430bb26dd2dce27cb2b162c97261e26ad2f062a622b2a28dd33c12d692b55244f2ff12d342d8829f12f4831a12961290f32bc2ecf3080331a244b307a29ed2e2b2c692e62290c2de933cd30dc300129e32d922d8a21a030cd,0x36a53de936003c3e2fc2335b34983611349332df306a39892d223896299d362f285b2fe93295309b2a63340d304331e22a983364321533762977332435c934b02ff036ae34552cd92f963be3325e36013a4c28e537052f5932ae31f72fe3318932ff3bfd33da37bd31e2324f324227bf3822,0x37dc3cea356e3cfa34983c7433a6334e364533112de53d8b2dbe38202c0b3afa2c0c34d435c833022bce377331eb31e831aa35a8334930bd2ba2352b36c6347c2c523a8334ac30402d233db932ca312939872dbf374232b834e1381436d3399a311c3d0835d63b0530f136482d3f2f3c3b79,0x2f06366d2e0732aa2da52eb52dae2a092f5a28eb27d9300a28b4327e26fd2e89247826e528a7272125742db5273e27e628d32cad2d042cc627222d902a112b91290f2f2833a4257f29f632f631762ebd342220082eaf27962c17293d2c3d297d2a87326d2f252ec32beb2ee82c76226c2e5f,0x34e03b7837c63eed36b3356538d1324939ce35a332fa385332563ea42fc1373d2c4831ab31b9306d2e0a379933152fe234573d7a364a30c32b2e326735e333722e81388539fe309b2d6d3832382238c03c1729983b882ede366837e737e12fe92ffd3ec538223956300b37b33123294037b6,0x346d409b36ae43a83434392d35f03512362b32cc33b838442d3a3aaf2d9e37932d7e309c3153306a2f5c377031fb366c307a36eb35c236392df731c43608346732523bcc378d337930043e4e385b3b123e042cdc3a092e9d394b378735a9353333543dc8397138f6359f3c0431d429173c0e]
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
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile1
