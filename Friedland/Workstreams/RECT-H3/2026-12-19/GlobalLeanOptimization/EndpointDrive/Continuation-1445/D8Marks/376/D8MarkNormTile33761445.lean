import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile3
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨21+j.val, by omega⟩
private def qds : Array Nat := #[0x25282f9933362d84272a325426762b3d2bbf33b92a972c5033582e582b2a3177345d2a4c2bfc2c382bb327322cb3316f35392f452a5d2ba12ba22a122b592caa30a131ea2c8029f62bad36a332322ebf2ce7295331e43892310b293d30a22a272de62e7d2c572fa7317f2e5824a82cbd278c,0x22cb2c4632ff290126692cd1289c29bf23583028287d2c202e692f3d2f982d512c9e27122c6e2c4b2a4b2a942c9e29362e3d29bd27292874254028622e8f2c8f2f1e2e4f2e7027d727692e932d642ee12b562cea297333f73057270e2e13265c2a91291e25822cdb2a1b2aa423312aad27e3,0x23982c772d542c2427432f9b29342b0626552dc529792bf32edc34512b672c8f3102236c296f29452c632b2a2c772c5831d42b5626022ab223be24162bf42d992fd82cc62e5929492a202f8b30872cf32c1229652e42376a2d0024262ece223c2a6c260f2adb2ef028ca2b3a257a293b24ca,0x221d27442e122e2f29962fc5275f2bc0279c2e5f2ec32a292d58322a2a8b2fc1322c284e2cc028d9303926462d7730f42ce52e942d352a2b27622753281b2cf92e7030712f8029a3268b2ee72afe26bf2f1421cf2a3831402aa222962bc5249328bc30e426f12e562ad02b9c25522a1623f5,0x24bd2ca82de02cbb2889302625de29192c6d32042f84309531c82e242e4d2e122f4c27bd2b392ea92b6329452b272cf13406294b28d62ecd29972bc8305f29162e9a2be93045289f29f831272f6b30462ff5280c30c0349e2cfe23bf30d128782c372a3f2aa832652e682e3022bf2b2d286b,0x24ce2859302c2ac72918339226f729a129c235de2bbd299532a22db52ffa30bb2cf625d02c8c2e9a2b9d306a2ab72f7533dd31a529f92c7f292626102d462e9b2f0b301a2e372a832a29321d2d632df82f3b2b272b9e364a327a29752afa27dc28b32b9f279330232ddd2af826422b1c2af0,0x2b172cc7330d2fe02e52328b33252bb72d8d374835622fc4376a3899353a35933456308d2efb314b368b2d5b36a231ad3878361a32bf31122d6c2e712f4634df3627343338d22e0e2da138d63512357f37422f3e385b39d032522c4c39fc303837b433bc304a327932fb2d92300331352f29]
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
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile3
