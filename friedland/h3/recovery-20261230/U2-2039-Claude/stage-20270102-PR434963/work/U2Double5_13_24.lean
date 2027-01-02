import U2Steps1324x39
namespace RectangularH3.U2Jan.Double
open RectangularH3.U2Jan.Binary RectangularH3.U2Jan.Piece
set_option Elab.async false
set_option maxRecDepth 115000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 32000000
namespace Data5_13_24
theorem finalCheck : run 3276 3120 trace 0 z39 >>> (3276*3120)=0 := by decide +kernel
theorem certificate : solve 3276 3120 (Double.rows 5 13 24 39 0x45e783e7a285bf8781f112044c383d33e81394425a90f9809 0x6479b51226e7a3f8a3bab0ee2de3cfe225f976adebdfa697 0x129c58e6341c69aa35b0167560fbf4ad8a1c1a7bc53b9ed29e3767db4a3a6f1a4f2b2955f7141e62266c1754f82418d0c3be811443bed69fd4862797dccc2bd 0x1e609781ee580a0c07c52a67450c3ca550bd21d05be42428b50b8eeb631dcd2cbe2747509879aafa784aaa4547db4acac9d7f404880fe02628bdda19ecf02105d4a0d61691328034286988727f0dd8a9651e5c5572eca714ff2f512600b4fbc44b80a638d22a6913cee5511c238fb7de3f6a81d9c4) trace 3120=0 := by
  rw [solve,initial,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39]
  exact finalCheck
end Data5_13_24
#print axioms Data5_13_24.certificate
end RectangularH3.U2Jan.Double
