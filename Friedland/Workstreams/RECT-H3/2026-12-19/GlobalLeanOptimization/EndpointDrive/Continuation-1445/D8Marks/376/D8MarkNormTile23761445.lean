import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile2
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨14+j.val, by omega⟩
private def qds : Array Nat := #[0x229226782bb126242a642db9272d264c28f32e822f342d392eab2cc42ed927092c2822142a212d5f29db2c1729b02bbc359f2a5e2aa52c7e27c326c62c9c28f62e88299a2c71278e272f2f952b232e772c8f2aae2f6d32ce2ca823f12ca925992c80275624632e6128af28d726ea26252509,0x2e832ec535e8355530f73866309032482eae3dfa36e932af3576353b37de3406395c2cb53176346a36f52bb3345133133455336e333435e52f543373324434e837bb35de3c552f692c5a36b4376037733c5e30f337cc3aee349c2e533ae92f6e37cf36ba312137a1362c32182db035e52f61,0x27e52a19318b2ac52a972fdb2cd6286a2be2324e2e5f2bb933152f712c5b319d2dfe2a3c28dc2de42d9b2ff02fa62eb532252dc12e3a2ea9300129df2e7c2c172c6c30b62ec529492694334b2d7a318a2e70289a2fb433c92e5229ca2e472b042e2c2ca62b6b333630eb2bd6250e2cf1290c,0x26622ca431bc2f7a2a4b32132e6e2ebc2c71359030be306e3321357b2f9b2fdf30bd256a30d230972dd830262ef733dc3290304e2a442d942bbb2ae22cae2eb9340f30ef30732a6f2d6d327d32962e8832312c162cd536c031b6292e332d2b0f300130922a6932ac30422d5426672a68294e,0x260729d02e462d4b2db1300c2b962e5c2c7a32c62dae2ea232c632322bbe32d9338326f12a98302930382b712d513274353a2d792de62b4d27e6290d2ea32e822fe6302f2ef32aca2ee331572f82310d2e9f2a9c2ec33a372e5827b132ad28a62ef12cfd2c5832ff2e992cd9254a2d77296d,0x2b3d3014377e2e042d5335ad31ec2df231f53a5e2dce338537903463356c309e32172c9a312b34ef318a321e33a42fda354630a22d322c39292f2d6332f230d8315235242f812a1c2bf53351348e334e35db3018337b3aab35d02fc535e82dbb31a52b0c29cb32e93443302027862ae22b6d,0x28332eef30562db928312fe027512d402aed33b22dec32a42e4831cf2e9a2f9b2fac264f2d962c4029872a622e262d1831542da92c1f2d222fad2d3a2def2b8c2d2b2fab34ea28d5298b330632c22cd42f8a2a6f3046352f2e94277b33d629752c962ba72c71342f2fb22ea2294931fd2a27]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark376Physical1422 (markRow j) k) =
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
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile2
