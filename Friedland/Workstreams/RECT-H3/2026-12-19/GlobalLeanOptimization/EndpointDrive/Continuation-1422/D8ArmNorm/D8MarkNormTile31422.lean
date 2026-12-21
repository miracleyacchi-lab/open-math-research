import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile3
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨21+j.val, by omega⟩
private def qds : Array Nat := #[0x376938cf34eb3db22dd22ef638132f2835e62d8a2a782d54274c31cb2bad2dfa27a52cf928902ae7296c35c72d9131e12dc5345e3155333928be2ff830f8330c2ec2342b305c29fb2ca9373a333431f036ad279033642bc630082db030ca2d5a32a33668351532cd2eb732422cdf274f3643,0x2e0733482cca35ac2d9c2db62e8e2ba42f2b2c2628d82dfa257e328928d82d6b24f52b712a8e276224a92db52b472c0b2abe2d912e312cc926092b342c072d4429582a8a2c5f2846275b31842e772f2c328824762fa329ae2b612bed28722bb3276d344632272f2229e82e922b88234e323b,0x28be317f30d5358d25dd2bb12da12b1e2d8e28a129ac2d56289b2da125c02d93282620c3282224f923d32e1b2b3529da283c30b929de29d1207128d62f4d2ebd29452d432f3e273d263f31eb2bc32cd12fc726242f6a24e82b5f2efd2a22298f272d2f4b2cbf2cbc24162c9824c323e32c78,0x2e8d349a34e238652a5a301a2b1531912ea2306f2de0320e2ad630ba2a9131932634261d2f692ac82a6531d226362c042db4339e31462e12245e2e3a2e372f8d2a7b2f242dc929eb27d734fb2e852d0733f222a033ae26f32aa12ae12fb32fa8302b35ce330e3349283c331f2ba1248231b4,0x254331c52e7c32152a302b7a2a7028aa2ae02652255c2afe24ab2d8d25002cb124872397265d253c23892cd328c72bc424f82cac2baf2cf822082c862b592e93283e2cea2ce725ed283430922d672cbb32ca1ff82ef423ef2f1a2c402d2129ba27062f7b29a6296a289b2d6b250e20472ab9,0x373d3eea3bfa413230e23dd43701355f375836be36ef3c2d34373d7633933a332e1b306d361833be31c039e3322831dd35243f1433e7363d2c00395c3ad9366f2f8d394735e92f6f2f743acc365730ed3d572d3c3d192ff534473abe3326386f335d3b6534a93ae232233b1932c42a8e354a,0x31db397d35373c49303435b93130310237c932a92cca321b2b20372b296c3286292b2eba2d3c2bf62a3531fd2b682ae92b9e35bb31fc336a297833943191326a316c2f71329e2bc32c5e378230032db63aee23ad362827a0301d2e802fad2d6d2d1f3a033213371b2d42346a2eab266c3614]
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
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile3
