import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨4+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x32b50fb8c6c82456bbab672cde0df02b90e3f656cc660d0d3849270c485b202ae193496e7f8e451cc740029e057650c987508e8e0c97cb0b09d99b20c104c8e3fdb4ea0b72b502,0x2f206a852b52accab4bde558c275317985269f4d7b52ab0a1e63dd256ffa3dff3af9824213cd96ee4ef448a7455859f1ebec34d7e109bfee387f6b8a7139da2bcda2746a8366a43,0x159a0bc3d1879e98b0c0c6f1e1694b272519406fae2708890e40d2e0f59b34ee6100e022698b00bfeff37d188a9e165f3e9d0b7d1cace6a724b4f92af271a2ea6bcc44ad9cf6c92,0x284ddc819e6c21f72954a4624d31e29f7f9434d572d1544513cb9b6e7acb2cf43e13acba9055466da665cd7d2c528d09f79c0e40af16a79133ce988fb22b3fd9ea783eb0c8c05a3]
private def qw : Array Nat := #[0x1fdb24531a561e6523011a1c223d1b8d1fe6246820511dab23ae22ba1c451e08215e201524ab1e411c1f252b20591cc22374248b231b1fc423151c98214d20bc25441b6728012359227b1f281d701edd23672189227a21b7215e260222f91e5b1c0721c51a7d1b1f23021b1d19ca29281add,0x1f1227d72841226c21a8203121881f6d1ed11e0f1f9f18991fd71aaf1e2d21d91f931ec61cd7246922ab1fca1e8c1c7e1ec4241a23101f78208126ea210d21f01b7e21bb22ad23661fd01b5f223e2925226f210023551fce24881fa31deb1ffe2294200823dc1c711cec221e1f511f21240e,0x1bd6236c1f931bf71f6b1bdb2140235a1b2320a8239026de2586213e26f81c7e1d18229d24e11f061aa725a3224627311ea1195822c5202e224a1f9c1b641b36226e1e8a22fe25d71e6624d620b5140c22701b77237624441d52206721761bca195120482023238928751ffa1f891d8e2292,0x225622d21ce4242c1d792143265f1d5424de153f18101f691fd325f617f91d7224671ed920fa1e5c24592454249b2050243f1973277b20d81eb11d16228121241f3a27311f0e200c227520ef253f1f17201d20b41faa21d51df01a611eb722bf24161c7d216523b521a61e871ed8212f2148]
def armX376Result4to81422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 376 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX376Result4to81422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x376_physical4to81422 (a : Fin 4) :
    ∀ k, (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX376Result4to81422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX376Result4to81422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x376_physical4to81422
end RectangularH3.Case3aD8Gale
