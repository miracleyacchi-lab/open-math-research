import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨8+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x1f9b725891c541acb619c5189d3f155c11efb356283a7bdac3039d66da744799607dc35f9b96b3fad311b4a2d92cfe5609042ef8b27af5675542cbd053a0147aa7d29d464478325,0x295761b95de6fc62d8d279ae842eebb0e5d271d513a764ca40e7202c88712c1d5e8e39cec4e6dfe04e846de95a0381f19ce40a03a5f2eca681dec48e86aaff7a530a912dcda31bb,0x17768247472d40751c5a9d2d77288e297fb9e602a8ca3f3cface4592a186a5782dc9fa70cb2c70b8e7fd245ebe2ee6e620e4989c0ed2ec8937bdd4b0911edce3dd7a0b9ddd5f62d,0x392b566df830fd6db1f663722072614f1767a3b33595acbdba276306d13b348a825855bcb2382916f3c1161df920400400000000000000000000000000000000000000000000000]
private def qw : Array Nat := #[0x2acb272d28272c2229331e852fdd29cf243b24452ab12443270e24022935251d23df290729ad2ff62bef2bd6242d212225c724e82a50273e2395293029c02a7e25c82c252aae253c2fe7270e2aac2e4b2a5f260b217e27442559264321dc244f27e32d792761220f2b752795290623cc2395,0x2a1620e7234f32ba2920256a2dbd318d2c692a0e24a12e812b7e2c55200928c62830247b2b2424de1c6d2bd728a828712bda25bd2daa2ce129b4246e27222ce4274225472d8329242c31256526d0282f230924ff21dc26e22b212ad12af525bf21bc2dbf2db224ca28b72ad923ce28fe2f7b,0xf87133e10aa1181144615151528126f159e15ae0ebd16d6113b1770146e129e1169109c0f9010d1164314630f080d610a72134812ba10770e5d10761180140712b410591073164511020c9f12e30f0014630df50dfb1124125b0f8e15ac142f12dd0ea309d5154612be0d450e22133713a7,0x0]
def armX377Result8to121422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 377 j * nWordCached1445 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX377Result8to121422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x377_physical8to121422 (a : Fin 4) :
    ∀ k, (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX377Result8to121422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX377Result8to121422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_x377_physical8to121422
end RectangularH3.Case3aD8Gale
