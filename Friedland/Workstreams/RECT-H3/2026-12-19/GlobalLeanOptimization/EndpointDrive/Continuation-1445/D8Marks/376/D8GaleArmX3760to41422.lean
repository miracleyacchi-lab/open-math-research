import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨0+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x1139248f3b955d0f8d2fbb3b3e181abe1d4174991dc0a67565e8ce1d30eafdcaf488384931b9938176c98a021cb0058af3cb1b7456c9de9972728c308d06ddbf83e53de02b2dba1,0x751ffe73bd430e1a316ab253ca3cb3a116be21f8763e1eca07e9e4e4bcf9aad2ab45589e2de8fe3af1300c24b3926309eef313ef4f5f2eff1569c4aaa72754a25af5b69490736e,0x16ad5f2fd35a6c72ae9e0eca002c659c1d17e61c8e79ef17490acb964370529e10ae4440b07aee532bb9c507cc673b42404aefde5fe1df2f4dc87093445450c892069d886958a1e,0x2db76ebbba470357cfabdbf6febfbcd0ddd7ee2c6d0d32064d36f25a8c5b08e1c50613c89f12722d3415df1cbd811a7aa512eb57541d4c363232de4fab4d4a9b7a60a334c24a163]
private def qw : Array Nat := #[0x1f371ec91b9b1c48240d251521df22091b31243421f92581225827e0284019081f30237a20ad1fd81f8e1df41fd328521ba5232c1c741d05210d251721431fb920fd22491a331cc523c620c41f7e225322c6207c21cf21f921b625dd26361f501dba1e5b1c23240f1d171d9b1f901dc2267b,0x1a221afa1f34205924fb1eaf23a21e1b21b81b71224523c61e76204f27d11c781e292123212322211e251d5721731be31cef1df11b991ef41e21229f26fe22701b7a228522761a5a27b51d4f1eaa220822332395280a22ec1f891dc81f22233b23cb20b8249d25401e6e16e327671ffc201f,0x2237202c28ff2881261619631c341d0421c8253022b725b01b161e10167122a625af2134251824911f9c219b18b01efb2026231021221fe7246b213b25a91ef91ce320e520cc1eb723f11f4620fa21171d33261e216a213919971f401be91cd4272424af24b2168f2301201e1c5d26191f89,0x225220651abf23b41f001f4c1e74202422e6205b26bc1dae1f18208e23b31ac017881fa8234321df22b821041e4329c6226a2661254d26501f43204e1e7a20541dd1225e218724041ec125661a191e0023b026f01d9123f51c5b1f651f4620b61f45225127641c0723c91df41ddd227826d8]
def armX376Result0to41422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 376 j * nWord1422 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX376Result0to41422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x376_physical0to41422 (a : Fin 4) :
    ∀ k, (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX376Result0to41422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX376Result0to41422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_x376_physical0to41422
end RectangularH3.Case3aD8Gale
