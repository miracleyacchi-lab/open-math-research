import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile3
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨21+j.val, by omega⟩
private def qds : Array Nat := #[0x3af83a153b8436de40d1424a3b91381441033ed327ba3698387131183e913b2a3efb36bf3ebc37c1328a3feb3481345030c43b5c31833d6a3cdd3f003f3d3c1e3cd12ca9311e423335e8330f3a6f3c5f38cc3e723a983f6a324b35503c9a33a837ba38b63f7f34f3371d4859361032783a9b,0x385832b433de36be3b7d3ea5357c383f389c3e0e273c30f334112d0034b639593a132ffa387632332f9d3c173065330d2efe370c2ad636cb3d4634ff3849357d39082a8330623bb331a42ad3387435b9373f3c0035e13a27325c34ac36be3003378832773c4133bc331d428c2e4a2e6331c1,0x3664343c363b38463b133f9e35b832fe37e9370a222e2e3b33e327eb3594354436f82d2d340d347729de37c92e232dee296533a4297335623cb834b0336d398737e326312d893d1a2d16263932072fb930c73638361e37f32beb2e5737242f10374e2fc03409308c366c3fe82a362e0f336c,0x295d2a3129d22dbd2d6f31712e072a9e2d842b5d198b2555287926832fa92cdd301324c3286a29f828b02d2222b22788242428a6273c29c233d52c1d2c5927c52eb6227e24232f5f24a31f212b7d2c482771278928662d3f257e27bc2d7526742d7828a52bfa26b8285b350826a622b323da,0x2de82a6b2fe82dac3325341a2d76301931bc34921b722a7029502a4c31242c8d319327142a8e2c1b25dd2f7b2d2427fb29692afa24ce2cee35592bfd2e7d2b992e9b245725432f4329cf25b82f422cba294c2d492d4f2e3c24f02b572b5524f22d6c29402ac42c5d2dca380524b727ed29a0,0x24e723b0280529b828c22c6e29cf257a2d3d2c3d19ec219025b022112c38290c2c401f3624d1249e25402dbe25cd23901f3d26fc2270277528d32bb6291c23a329bf1f0923b72bb0219f23eb27d32500288c286425c025a722a724e02af42674297c247f25c3226823c430cc205f21d1244c,0x3a7f2da436f63267343135b8323130dd35683ab623362d292feb2a15381e30f234f22be735752f2f282d312b2bae2d7c2b6a320b26f730513a7c32a230d8358b31862899258638562d9b275031ee34642fa333a7360236b7299d2ccb33d92a3c2faa319e35922c2b31ec3ecf2d032aca3014]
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
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile3
