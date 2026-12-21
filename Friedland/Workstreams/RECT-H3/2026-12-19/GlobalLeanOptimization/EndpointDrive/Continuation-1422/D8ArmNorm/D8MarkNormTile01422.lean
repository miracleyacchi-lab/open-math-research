import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile0
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨0+j.val, by omega⟩
private def qds : Array Nat := #[0x2e902f582aeb332828a62b442bce23183005267727132734285a265122a824c1278c27dc1f9d240c242e29f722a32996280f2c8628b729a4232e2cdf2aa22b7f24e12fca25e628d824372c7c284f2a652ffa240a2d45278529792689299d27e927ef2e542e0f2e5628972be827301f572de5,0x315033d82be032f02af930b029ae293a28882a8d2bfc2f9529ad308027072fbf236728dd2b282b1a23472e062919266b25be2d512eb82d93250c27dd298e286726a72c3d2c46239e267834cc289c2dac31a51ff92b2f27d3287b2c6f27382e4d2a5031bf2f812e88275d2d9a28142592313f,0x2bce35f932bf38ff2cb635c430932ec233e42b342b962f162b67330e26d530f326d12a0529002b93264632512b7d2aed308c31e93279339f291f2b952d1130a12ed13687320d2b392c45372b2d302df133c926e8348f27c02f362d7631442e0c2d043268324031d02a9e33e42c1c200637c8,0x34f439cd31853f962e0f351f2f3a313734032e792ba12fc62adf31702cae33a829802ff32c472dc725c4306b2cbd2f762edf31d12bc7329828f22fa2305631cb28d134ea33ca2ecb2bc2359a32a530683a0a2aaf35302d4f32492e8d2ecd329c300539f52ee734ca301133b52bde225f373c,0x2f663a33325f38b92d30317732692f4d35ab30d829ca34202aa0351f2a6332da2aff2c0d2cce2cfa277a2ea62fe52eed2c4f3190351c31c925d6313334dd34502c6b321430392df42b3336de2f5b301f3564273432502bc72e6830c630ba32ae305337d933f336cd2db42ed82e8225ec33fd,0x3a813dea34183f5e2f7835da33b43656381b33472dbd35e62b903a182c62373d2d592f50363f2bd42f5a374f334a345830ec363b2e5032b228b13351320436952fee38a2319a2ed92e7b40fc393635053d64292538a62be13412347a3181335631d43dce373e3d812f4f346530322d823764,0x35793b1537f541d52cce37dc342d35bf35fe33f5330f38f62cf2381330e533b32cf52e1b30852d482f7437832d8d322f2ea2398633ad32d82cc43387379633042efa37d836212ea42f96394f35a42e883c872cd6390430c031ec334830bd3288334c3d16335d388c31c83a9f3370291039f8]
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
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile0
