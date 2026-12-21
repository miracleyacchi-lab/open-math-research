import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile0
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨0+j.val, by omega⟩
private def qds : Array Nat := #[0x2f62281329ea2b672c2330962f752b222c6a2f341ccb286c299521ff345e2f0b2d9d24682e042a2824e02e17241c26c3250a2c2c228b29c630272bc6301c2b8d2d101ff9268e34d0286023c7299a2abf2964299a2d7b2d1524cf2717301f28812c0728b42e8728aa2aa73577287d271b2e23,0x30202d9828dd29e1327d334b2eee2e51342436051dbd2c4e29b42536316b2f6d2eb32e042f2a2bbb2aa12f4b2709292228a32e9724d1306132402c4c30f630de2e77206f27f52f9a25da27392ecd30812d95312c2f2c31cb249d2bc02daa290d2ce829842f062c4129c037b829a02b892d44,0x34c22dba2ece3306370c3935395f3356385833271f2c2e57327e26fd31d0324132d92b2b30bd2ff42d8d39aa2eff2a7d280c3310280132e2386236a232c3359a35a0256a2ad038bd27ea2bc8331f303234063704359e33aa2bf82d1737772cb937712a3a318d306d31ed3ca727c32db231d6,0x33ca2cf432e532c432e932a834c4307538e5373f20b62e4b2d6c26c33956306632492786314a31c52c69326b2c6b2b0e276033462acb328135e7338d338b34ba313f26db27ab38b82b0e2b242fe031142f3231d134ea31e3280429d4336829c83021294231452f1c2fdc3e8c297f2c752f7a,0x3e5f35ea3d1f395f3cb03ed63b5538f43f8f3e39278534b938683219415240293c2734133aa03c8c32ef41a636373495322d3b9a31603857413d3f473c263ff03f6f2a1b33ae411837a232a63d223aff398c38e43d48386530d437613e4435c8390435303bb43add37fd49932d2534403538,0x31362972303f34c036bc36c833aa30d63400305720cb265134cd220c3237329631c42a782ef52dba290434d62f892c9527ee3611293d31523810355331b533ef3135248c2ad738d32e46266c34122b062de032e030db30be2ebc2c2336252bbb31202b5c30c12b1d2ddd39fa26e02cbd2d9f,0x370233dd3870350e37963ca936f9354a3b5f3cc123b82fa130fb2cce37e8333a363b2ee631f234ab297c358d2c7a2c5829653469254331ec3a1e36f43281349b34ef265e2c5237d82d3d2bb134a0345e334f3689388635522c762e12326b2a8437822e4332f92a022f2040c529e92e3b34b8]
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
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile0
