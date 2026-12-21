import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile1
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨7+j.val, by omega⟩
private def qds : Array Nat := #[0x274030e43aa532a52ce83703323932022e1f34db31e233b5363536ce346133e433da29e52eef36ea2fc832392cc732aa38662f6d2d5c2dca290c2cd6325533b43274328531902ca52bf03814340433b532992e8e327439ae34d227ea37522c0430a92fe82d8d363533e4312f26712ba82b97,0x27db278032f72b202ae8301828f729e02ad22e042e4d2d80306830122b9b2f122c1a2b3c28572e8e2dbd293d2c91320432ac2d9028972b66285129112f66327430412d302dcb2c16277432e72f9a31ea2e812be52cea34cd3401216f2ef926462e132a36291a2ed72d222c8c253125732670,0x2fc030c536d334e731c83733309530d632983aee356c33bf3800377e354f307d344e2b02333933fa348532ed321034e538fb32132ec9329b2ed32fb2358533c838d1333937c530b72f503769363933ce389031c335d43b11330a2bf536e82ccc36bd34d0316838a630c5354f2b0230f22ef5,0x247c2a7332182a03292d2f3b2b09297a284233782ee529af2db52f16302f2b602b5e24e02f3229002a5a2dee2afc2ed12f632fce2b82273d292528132d182ca333772e052c4e27e529b62db12c212bd12ad1294b2db231452eec260c2d3d25c32b432b072384300f2c452fbd24c6277b29fe,0x24fb2c6533ec304f28292faf27b5282d289a32c62ccb2bc4322c311c2e5a2de832c32a9e2dde2e4e30c92b9f30602c553454304d2af4324e2c722b712bfd30262f1132963389297026c4352136073030319b2daa30df36d032f929d132ac2aeb2f302cc72d482fc030fc2c2a28502ce62852,0x24ff2c3f2eb4296f24ae30d3272d295027cc300c2cdd2dbd2eca2f0630aa2bd12ed626442c7c2ab22a3f2b2029e4298c301f2bfb287a2aae2ba828fb2dfe2aa62dc52c0a2e8e2b00287c2eb52d132bc42d28297f2ced2ff32ca426a02d2424f92716250a246e2db127cb2b1726542b79246a,0x2a2129f42ec02bcc25762f102ede2650284d33362863252032f22cce2d912eb82bb22552283e28932c6c2caa29d129172f632e7929042cfa273724742d162cbe31112cb12ba9242128652f212dec2f5c31152a092dbc35922eed29b02d482a532c152b762aae2f5e2dce29c8251829f9279e]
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
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile1
