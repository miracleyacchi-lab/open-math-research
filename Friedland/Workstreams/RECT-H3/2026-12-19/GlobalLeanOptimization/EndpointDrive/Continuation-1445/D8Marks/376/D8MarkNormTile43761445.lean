import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile4
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨28+j.val, by omega⟩
private def qds : Array Nat := #[0x27792e4e33dd2d4f2ead35992b03317d2c35364533ff325e333332243775375035f92c482efd30f32faf2c8d31d5337d361630df2f1f31e22f20302834be2ecb3669358235e62f882d1a335831a7347731e22fef30fd3dd7344929d930362d2931de2df8290b36aa30ae2d47285032682c72,0x26b8304339a134a732b337922e8333b72fbe38b9346e37283939363c356e384e3b2e284a3310354e342f33dd31b738833cb334c9338d3281308c2eb2379037413a47340f396a308830b237b13620389534482fd3345a3e7c38bb2a773ad62a79340231a130b63ac7348e38ec2d4935f733f9,0x2340303c32e827782796344e25be29bf28ac33242c772a0433da2d872f18319b33132b3d2c852acc2ea12cbb2df12c6634c133eb2e462c32292529d42d4d2d64333d30aa30132c9b2a6632a42c8c2de82e4629cc317b36262dbb267c2a082599292f2a5b28092d272ab52dc427e42d96294d,0x25fa2cbf36612ca72bba3b1a2bcc30052d9c368732ab2e5036952eee30d32e1833fb28612b9c324d30802e122c8c3369377f31de2f28301b29a92cee32402f9232f52f472d5a2d222dce3793326d337733722c09341c38d530f527b2310428e72f7f2e152de0361e2f962e6b286a2b382a9a,0x24712bff2d672ae72a452cbf28f82a1b2c0131342cc63132336a33172f022e3d31b32741292e2eaa31f52eb432532bfe359b2ba1274d2c1e29d92a2f2df02a982cdd2edc319f2c482af334e52fe92f3e32ea2c952e35389a2c0a2c2e34d028e72ae627b42a7d2dcb2a1f288c274e2a4b2a6f,0x266930de30e8345f31b6319e2ce02e9b2be73482351b2e3c30943b952e2d361f34a72dc82c8030bc30b22c7b34003192370d341f2d182d982c482d9e2ccb3294309f34fe331a2d432f49359a33252de331982a2f335a38212dd72c8036fa2c45337c304a2e0835152f7432592b3d2f362ce0,0x29fb353e375a34c531ec3d0331b533b334443c6934a035713b5236e3340c3ac73e7d2d3b362e39c938f9325e3475392d3f1e3a4b35b0341c2f753143350935ca3ad73974384b304035b93c8a39913ab53c14323b3be343f0388e2f5c3bca316b34bb35a233523900390737072f3733663220]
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
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile4
