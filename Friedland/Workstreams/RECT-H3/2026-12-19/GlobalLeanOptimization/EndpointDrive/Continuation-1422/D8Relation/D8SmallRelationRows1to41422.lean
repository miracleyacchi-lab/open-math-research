import D8SharedHData1422
import D8GaleShared57_1422
import PackedMatMul1312

namespace RectangularH3.Case3aD8Gale
open Gale Matrix
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev betaBlock1422 : Nat := 2^27
def paddedSmallUBlock1422 (row : Fin 4) (r : Fin 2) (e : Fin 57) : Nat :=
  ((((#[0xf876b6a7eb87ab80904a5032029b4b870960bec6b88da37f7a45860cdd3cf072905437f1b0e0d09afac5e5d622a519d7db70403d4450742a988bbe3f79c3fbc3385e68e085c6c09fbe522e4e1d98ae3712e80619910c11106179d404c7fb01b09e12f36fdeeea2cd1e415b508d370b03317a8c05f38f54a50c6c3b7f543ae69d778bc4c88a01cc044f6a3fae,0xe6eb6935b6d759d6a485cd701ae5f08e92f11123b5616df46ccf54624107cb42aa960325ccd51c671f0593ea9c737e23514b78b9d2935227a795525eb4a3c80b6140fbbae902f6367b1fa07f9f5e1d00e996b62cd11b3d6ca74f64851f397394458aecb5c92ac8b832ccb5fa53f9d8f951b924b3257eafd9a578b180bbc702e9ac3c7171974d86d3082888b,0x1e9214da7b6a2ebea56c87cc7c4cbf6c2ed81dafb2d8f2da13183c906e3d53e57d142a0e8235ff0846d521f1987aa3821584adab2744b84d5f16c90f04942f7845f3a8c35aa1e13b3d1304bf400dd93c841e6f010ab06d027ef1990ec4f4693795be9f336362c56c3125159c15e35f8c41d454bf89a8618047b9b98cd5e2bd814d3ae0597b49d99720b04c73,0xf0e66e1666a5ac88ed390f09761057e95322aaea6af61e9e78e026cc52f17381474b401bb0818b183036188604374ccbc4b55dad059a92ced8128a34a743aed6d1b6922d71ead02868c0048b68d3ce6ed17e164bc830d8e2a6765ca005e79b25ca0294f9a379041c6f1a5ddcd87ca6c586bc5e957e51836eb99e33e37af95a29400248658131def21b409916] : Array Nat)[row.val]!) >>> (10*(57*r.val+e.val))) % 1024) % 1009
private def weightsR (row : Fin 4) (t : I2) (e : Fin 57) : Nat :=
  (paddedSmallUBlock1422 row 0 e * (L2 0 t).toNat + paddedSmallUBlock1422 row 1 e * (L2 1 t).toNat) % 1009
private def hr (t : I2) (e : Fin 57) (k : Fin 8) : Nat :=
  sharedHnat1422 (smallSlots1422 t) e k
private def rr (row : Fin 4) (t : I2) (k : Fin 8) : Nat := if 8*(finSumFinEquiv t).val+k.val=row.val+1 then 1 else 0
private def quotWords : Array (Array Nat) := #[#[0x1670896f44f2825dc15038a0b452b02c9c,0x15298bc984ba8248816108bbf054cc2ce4,0x198f8adf0561a2f9619698a1d4466a2db1,0x11ee0adbc4a2c283215f40a3885d7425e6,0x1d5e0c8e46d182d7618218bd004bda2c85,0x152d0cf8055a62ab317970a05c54d22c16,0x11e10aad0537626e115f58afdc5a782e1a,0x16298b270501427c2151a0afb85b7e2cc3,0x13960b1ec51502a3f16910d4f44d06334f,0x15610abf05d72373b19c20b0e45be42e46,0x184f0d04c6958339516fc0b55061642d0f,0x13cb89188534e2c8513158b4945c30279b,0x14c20a9186a662ee513ff0a8b465ce28e7,0x178a8cea86ebc2ce118d10b84c5a542b39],#[0x18c80a94c51062b1318898c2b8539a3396,0x1a888d7cc63162fd916d18ba1060643431,0x144689cac4daa260e16990ad7843322ae1,0x14d68bb5c5d2a2dcc18ac8c22860c8324a,0x1bef0da60767e2f9b1b250cc70541c32f2,0x1bb9107006c343c721d1d8d9d4796c36e9,0x162d8b8104b4627ca17de8ae7c5ab63322,0x196a0c8ac53ac33cc19b60c34864663072,0x166d8d0a45c8a31a8185e8fcc45ad63714,0x18bc8a52c5684346d18f48ace458ca2f47,0x1b280da7c7ddc3cb01c308d6e073462f1e,0x13ac892b846dc2f7f12560b0185872223f,0x19880b9a46d8033a718060d63067303253,0x18068d7f07a602ae11b598c79c67e42daf],#[0x157f89ea84cee2a3817378ade04bd42f75,0x172b8b4845236254a14050a618528e2b79,0x19600a64c4dee33921b120aee4461c2f89,0x17e68c6d46766302317f10beec688a3358,0x1f228cce072d82dfe1b030c9ac580c32d5,0x17c70e7f06a2238c01aa18c9846c14345e,0x14f08b61452da255516070b27c53fa2be6,0x17820cb0055b42e7818268b51c630c38d9,0x14a70b8a45d9c313f17640e3884f2e3678,0x151a886484c602ec212c789ff047d0289a,0x19d08cf747112355d1b410c01062663117,0x177b8b0f06294349a14510d30c6e2e2dde,0x17588868c648a2a28152f8ad1456d0267b,0x15b88bc68657e23cc15300a4d05b482164],#[0x170b09c2050b8278317c30aaa052722de3,0x18188d58c61ae2eca19070c53c65b22e36,0x1ad38abd857982f8f19ff0bcd045083498,0x160c8db406420320f17ed8cc28703034cb,0x18680c3e0662c28cb178f8a4fc4dc831a8,0x17568c7a056a8322119d90b53c57e42c57,0x132a89eec42a624f016530b2b84cf03002,0x18bc0e0bc550e320017c30db8c691e3686,0x14780b5e050142e0116ba8d800474633f5,0x1b948cac86f4c40731a6e8cc9069a8385d,0x19f18da946e5c31b218850cf5066362aa7,0x16448af68600c36a517b30d590716a2c16,0x15928977863222b9f15b08af206a7a2651,0x17b78c5786e382b1118748bc9863b02b0c]]
private def qr (row : Fin 4) (t : I2) (k : Fin 8) : Nat :=
  (((quotWords[row.val]!)[(finSumFinEquiv t).val]! >>> (17*k.val)) % 131072)
private def wr (t : I2) (e : Fin 57) := pack betaBlock1422 (List.ofFn (hr t e))
/-- Check eight lanes at a time after summing the two donor weights, rather
than building a separate 112-by-112 matrix of materialized selected entries. -/
private theorem packedR : ∀ (row : Fin 4) (t : I2), (∑ e : Fin 57, weightsR row t e * wr t e) =
    pack betaBlock1422 (List.ofFn (rr row t)) + 1009*pack betaBlock1422 (List.ofFn (qr row t)) := by
  decide +kernel
private theorem hR (row : Fin 4) (t : I2) (k : Fin 8) :
    (∑ e, (weightsR row t e : ZMod 1009) * (hr t e k : ZMod 1009)) = (rr row t k : ZMod 1009) := by
  apply zmod_product_row_of_exact_pack (B:=betaBlock1422) (p:=1009) (by decide)
    (weightsR row t) (hr t) (rr row t) (qr row t)
  · intro j
    calc
      _ ≤ ∑ i : Fin 57, 1009*1009 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_of_lt (sharedHnat_bound1422 _ _ _))
      _ = 57*(1009*1009) := by simp
      _ < betaBlock1422 := by decide
  · intro j; unfold rr; split <;> decide
  · intro j
    have hq : qr row t j < 131072 := Nat.mod_lt _ (by decide)
    change _ < 134217728
    unfold rr
    split <;> omega
  · exact packedR row t

private theorem L2_nonnegative : ∀ r t, 0 ≤ L2 r t := by decide +kernel
private theorem cast_weightsR (row : Fin 4) (t : I2) (e : Fin 57) :
    (weightsR row t e : ZMod 1009) =
      (paddedSmallUBlock1422 row 0 e : ZMod 1009) * (L2 0 t : ZMod 1009) +
      (paddedSmallUBlock1422 row 1 e : ZMod 1009) * (L2 1 t : ZMod 1009) := by
  have hc (i : Fin 2) : ((L2 i t).toNat : ZMod 1009) = (L2 i t : ZMod 1009) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ZMod 1009)) (Int.toNat_of_nonneg (L2_nonnegative i t))
  simp only [weightsR, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hc]

theorem small_relation_padded_inverse_rows1to4_1422 (row : Fin 4) (t : I2) (k : Fin 8) :
    (∑ r : Fin 2 × Fin 57, (paddedSmallUBlock1422 row r.1 r.2 : ZMod 1009) *
      galeReduced1422 L2 (sharedH1422 ∘ smallSlots1422) r (t,k)) =
        (if 8*(finSumFinEquiv t).val+k.val=row.val+1 then 1 else 0) := by
  change (∑ r : Fin 2 × Fin 57, (paddedSmallUBlock1422 row r.1 r.2 : ZMod 1009) *
    ((L2 r.1 t : ZMod 1009) * (hr t r.2 k : ZMod 1009))) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa [Fin.sum_univ_two, cast_weightsR, rr, add_mul, mul_assoc] using hR row t k

#print axioms small_relation_padded_inverse_rows1to4_1422
end RectangularH3.Case3aD8Gale
