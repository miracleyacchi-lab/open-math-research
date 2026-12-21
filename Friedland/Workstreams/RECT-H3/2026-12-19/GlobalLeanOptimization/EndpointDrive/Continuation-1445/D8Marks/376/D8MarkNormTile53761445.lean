import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile5
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨35+j.val, by omega⟩
private def qds : Array Nat := #[0x26e823fc34982dfe2cce2fd12ab52c7b2a53320b31a8280932482f0a2f8c2cee2ea426892c342e742f612a112b2433d5344c30672c8e2d2e28882a542c7b2fe231562faf2f8d2af8299832b8310330ee330c2c8e2bed3a133053263b313c2ba0308732ca2bf3300f2cf32a4126072a7f28a0,0x26162b6738162f182e5034822b842c892d8d354a306c2cc5352e303c2f54335933972ad32f3a30952f4a2f65308733ae34bd352832b62e3930672c70313d31d2355b3367325f2d8f2b6935f53355333931aa2f15305f3956344029db30032c58302b2fe52be33176313e30a329ee2f822a39,0x210928402cb529df2c5c2c3f2798283d27782ffe294b2a792b602f3a2ce0313a309e2528280c2b472bed2be12ce52c272e632e39277329de26a0259f29d62bfb2d492dcf2c06293728f82cbc2981291f2cf8261126a934f12c4d295e2b0b26fa294d299623592d4d2a3a29be247528ea295d,0x27d82eeb35c82f3731fd37be2dcc30392a9436aa344531fd32f8343e331f339f35fd2c842f6830ae36a32d7d32b4356e36f035892ed52e862a5d2f02303034a33453306032d92e712e6c35f832bc33dc36f62c8633773b6e339e2a2a36722ab232ad3001298236652ecc2f6e2e6f2e4e2dbb,0x2a742f86389a37aa31c339802fb4352e30e7393837bd350739933980380433553e6e2b7e37a937e8395732da340c36db3fac3555344436a332813303352a3448364037873999331f2f773d4d3a0236763c2e31b038de3f0e38742d163b3830c0359e378433d13b88349c33d930ad36c22f00,0x259531d732c52d142b0b33562b382c8a2e0336882f7c33b834b0348d2f2a2e9831af28d42d5e30052d86300530dc339a351f32d52dc82e4a2ed32a392ff33073320c318a334c2a732fb635ec356e31792ffa2df8355736c82e392b28374828a72f93296a2c0732d3300b338127a22d692cc3,0x2fd933e93ee235b834e23f493539367b339b3e57373a37a33c013a403a143b3f3a8f332836c637033ba238f537273a083d5a3c1238dd37df32882f2f396a3a003d583ccd3c8c353934b23e1c3b17387b3e7e346a392e42f63bf32bf33590322f35dc34eb31e63b55355a331e300533d52fa7]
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
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile5
