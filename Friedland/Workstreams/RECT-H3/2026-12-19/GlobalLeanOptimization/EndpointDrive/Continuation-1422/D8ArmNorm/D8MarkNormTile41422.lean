import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile4
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨28+j.val, by omega⟩
private def qds : Array Nat := #[0x296035f32d1d380a29ae30682a612ab12dcf2a9c27d82bd428132f7a2ab131b028302702293f26fd20bf31892be52892285f2dd82fcf2fda23512a7b29f02d1b26ae2baf321227ba27bf32682e5f300a36ea20d92dff27ea2f282f092eab2cfd2a8d33232e49313d24b62f2024d124e22f7a,0x2f313bae32723c1e2efe34992e6c2f182fb12de52fd42f9c2bfd31f82d45309328cf28892a062d78282a344c2a542fe52ebe30253449318326f030f8316b36b42eb1310f2da32a36288637222f7d31393a6422cc344329ab2de6321e30883029311f370b360534912bf633ae2c7a268f33a3,0x3b0d3a91369d3c492dbf389b330f3141365330c630e237012be8375730ea378a2b492d4034bd2cba2a6a36f93414306a305839242cf92de0286b35553782303427d036f335942fa22abb3a5235e4336c3abd2d9b3481330f32c3366e2dd9338d2e3736c4322837f9311135612e852c533494,0x3a9d410e3a6741eb33d836b63b69364c381435e13228386031573cf737dc3a7b32212ef13445328f2d673a43352637a938a73d64370736f92a0e3434371534052e1038d23c6831ee2fcb3b313f693d9f3c162c763ab330f13acc363a34f9367b34063e653cd63a8030a43827321e2a0838c6,0x36ee3842363b3b5d2e7333f933ed2bfc379d2c792da034902d0f353d2bcc34952ae82c2c2e2a2e322f35355b2e4b2ee03001392e2f2c2f34270e3649330332702fb7341837da306e2895392e30bf31f236752a8e381d2bb7338c309f32cd325b30be372f313c34662f9335b22a4a265e3443,0x3d744205400843d637883ca33c1b35ab3930377134463c75324c3b3130653f022c28322235cd33fc2eb73bb4360a387d34463b3137303cff300839aa3c7c3c2537343d7c382c2fd43126431936653b433dc02c253d17344d39ec3a49374737443c0440cc3ac93b3736a5385131912b173b62,0x3397359b2a2732262bec302d2d1f2a91313528722aa72d75275430e724ea2a9526e726f426a72a6d26bb304a2bbb29d228172cf52c0e2aa920a22e102a902b322bca30182b00279727e335592ecb2edb35b2204e2ee925de2cec2b962c272b4428d53130306a30ed27ba2fe82998243330c9]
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
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile4
