import U2Steps24x36
namespace RectangularH3.U2Jan.Double
open RectangularH3.U2Jan.Binary RectangularH3.U2Jan.Piece
set_option Elab.async false
set_option maxRecDepth 115000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 32000000
namespace Data5_12_24
theorem finalCheck : run 3034 2880 trace 0 z36 >>> (3034*2880)=0 := by decide +kernel
theorem certificate : solve 3034 2880 (Double.rows 5 12 24 37 0x1a57bc1c4800fd88aa902991edac69589ad4764bbfae5bf 0x91773f099675afdaaaec5a74d63a159219d435bce81cc9 0x4ff3948a30288eb078776914a67c0a97b83c27a41fd76edf0990642be69c488e38b937d1c68a23ffeacd0807e3a8ce2e9d74ab165c01456 0x5b36e609c610e42e282fa3b77431328efdc37d666dd619b20e25cdbdc4087998683e1fe1c7b4fb198d071da00cb49d1db1c57f67550d3d26999d3082dc59706aadb08c14f0ba4fb3e6c556e2a91eec81f2baebbe644b39c0861719fe59c65dab4515e657c51503d91c3a0b726bc099) trace 2880=0 := by
  rw [solve,initial,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36]
  exact finalCheck
end Data5_12_24
#print axioms Data5_12_24.certificate
end RectangularH3.U2Jan.Double
