import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 6) : Fin 37 := ⟨12+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x237f081ae297ef7e487efdaeb6ec895305d433d4f8516e641f16e8e82649486c8d27ac903e9d7560a6a3fb0ea7c78d8a0bafb7ce38fab65f65550ea1a40ef25d2ee13a172e5cb43,0x3e85c35123d843515c447e07ec7f2d2259a32d45f6bf6584e61a269dbd3ac6c8a97df146ef7a061e6e46d4eca78bfc1d592fbc65767c1cc5294296be9263f99190ddd8df2f210ca,0x3d4327675ea990a6048868aeb29940deb16f49fc1e616bad3f5b95a718c5650dc9afa395c06931825cdb0561e161e09f12557192ecda5dea893b3869946a26e09ca5d676b467cbb,0x1739b1d88bb40be9642154c2da092016d21d437132d316ffd99dac1587b878277eab49949f32163dfd3ae6dbe9a8ca26be352b2e08420400f99eebee4cf3221f81660f55220c66d,0x2bca739f058fcd410bb731ff5a8eb894c3da0de2403daa2982533ef435c62e75fc0525a59687c28dd9f04795ccac64c1f6b321e827d3bfd08d38db80be739fa08a09a0f4f693ad9,0x3ab2be2b51d654fe39e426b731051dbe30c0db662de42151d68c7931265082dc9040045eab000cd08ec420fa81bcd09c3925fdcb3b612d6100c44d2625afbaab570ec99cfc2e3a1]
private def qw : Array Nat := #[0x6bc0a440fc20a420bc00ac209910e0d06bc0a6e0dd30e500b4208a50bec0905078b0ea608ad0d0307ae0c0d0d0b0c6e0d1b0d480b58079e08e00ee90bb00b15098a08710be80adb0a650910066f0bad0ffc0ced09a10afb0d5009780b690dd20b9812670c12090f09f70bd50bc90fb20d29,0xdf20bd70a430cf20b4d0e990c070b7909d807ba0cbb08170e8d092f0f0708fa069f06d50e360a000caa0a2909ee08bf086709580adb09110af50a940a140ade0b740e7b0b2e0c030bab0aa00ace0a000b720c400ce90be309890ddd0d620dac08ae09240ad608ec0ab109030bf607a20e85,0xaa30b5a0d1a0d370d7e0b310c290e2c0c5209220bd307cb0cdd08d20b0406a70ad409b20bc50e7a0ce90c720a610c700a8c0e0a0b4b0c780ea40c760c130cbc0a440f940c1908eb0b350a240da10b9c061a08ef0b110de80bba09220c9306bb0db409a80b0906610d54082c08cc0b410c2c,0x8fc09d10a7409940b520d5c09cb08340b7a087e0e580bdc08f00a480fb70a7b0cf90ac40d8b0b620e800aa30b3108600bd10cc80b5307ab09fd09f50b6b0ee00e5e0e790a9a0f77076f0d28099708e50dff09a90b8d0c120b640a5f0d9b0edd09350bdd0cd30cc1099e0ac30b1f0a540d86,0xaf609160a140acb0dee0d6a0e340b7108630a070db10e6c0aff0cc108db0ab20b4808d70b53093a0a7208d10b3f09450a0207fe070f0cbb0a140e940a490ec006d00b130c010c610c1e0a2f0bba0c150b070ba2096c0e850b5e0c1e0b9d0c6c0a250d570b86092305630c2e077f08e90980,0xc6d07ee09b90b2f0c7d0c5d0cf40a0409570cfe107e09c908490b4a0b9606530d7709b40aaa0bdc0c560a4a0c350b0f0a690b16087a03aa09d408e90ede0b9a0c9c0b420be20b620bf70bef0b8f08a30be60e010af406ca0bbe0b9a0a1a0ade09010a9709d20d940b06072f0bc805b80c20]
def armY377Result12to181422 (a : Fin 6) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 6) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 6, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result12to181422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical12to181422 (a : Fin 6) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result12to181422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result12to181422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical12to181422
end RectangularH3.Case3aD8Gale
