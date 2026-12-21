import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile6
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨42+j.val, by omega⟩
private def qds : Array Nat := #[0x2d4f2e7d2e0733e831ef37992d6432f131582f3322eb27f82929284831722e0e35792b54305231ec2cc735442ce42a282bac31e129fe2f573a1131fc30f02fda307826072d7135632d7728be31d42f7d2f1430402f0a3381299f2c0033752a9d2f8c2b6e2e792d532c983c6925822b1c28c8,0x2b65282d29922e432cb034522c902d852f082fe81b7f28be26c5222c2c3b301029ec269229452c0625672f8a28292783278c28d724132aa72f9b2f162ab429802c7d1f2a265c2ea1236f21ef2e3e298925f429fc2c422b41256028f02a3928732df525d1275f27cb2a72307a2051243f27ca,0x39c92fff35f83aa5391e3ded39773c733bd73a3122ec31aa369f2a2a3d2f3d0738eb2d0c340d32a62ead37ea3235302e2e8637532f6f34183a2c3aad388c34e138a2296830bc3ea232332b8a3731316b310c34f7379332a22deb2ef439932e19325f3006392f2fba33d83e4e2b342f7a3449,0x32d629c32fe72fe8337738c331532ec5344b34f720aa297e2eba243230bb30072eb128c730112bb326a935672b462b2228363134279b2f653304303b323a30a035451e8f2af334bf24e1286032442c682fad32c22eef30c328113142329329f42dbd291035282a532e2937fb279129c92c60,0x2c362b422d8b2e4e2ff42ead2c702d9c332431081fb823832a4022b033682c932f87266d2e0e2e7127f32c4f29e22b7426cb2edf26c52ea9327d2b5727592d642fd421f7280b328f2e3021cb2d8827292b232bc92b3a2bad265728272bda25472b05291d28ef272c25ac36f2230325c827ca,0x384432a3364b3c443b5e3d5537f035f63ba33cd0240635a130eb2d99385c3a9f35122e80380c33cd32323bdb329f3183320436b42d0f339c3d71399437d2399a378c2e96326a37692dfa2df539c1393b37303a0b377b3b8730e732cd39a32d3538292fbb371c32f1340245992be331b1336d,0x34493383374939583f653f3f377f3bc73d163c6b252b3184337f2b3938ce35c63a532fdd33b0369f339736a333dc30e42f993a1f2f23389545d13661382337d733712dba2cc93afb31192c0338f638e4329a380f397b3c463160328239e02c77380e332235ba32b133ac45562de3324a3165]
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
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile6
