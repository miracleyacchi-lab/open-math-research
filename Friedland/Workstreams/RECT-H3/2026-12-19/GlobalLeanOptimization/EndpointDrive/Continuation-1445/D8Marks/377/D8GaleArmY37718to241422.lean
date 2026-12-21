import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 6) : Fin 37 := ⟨18+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x152f5a610338e817b16c72bb39644d6114f355b3ba0c38e41653d13535327046b54634fac62c8929a75791b94c60d5d74acb62868e4793027831ef2d1652859023954d0738ea7f0,0x3d781a387ff65f55eadbe2ed29e858da27d1de0b274b94bdb201b430f24ca4e7405b5dad22132a060e3d68c2e49ab77645537d978b91698fac2dbe7036ca17455d7b2d9e1596f0c,0x3296c31ea0d5f6c0d4f0923ca2a80b66f330866d9a9b6a6e4606708971c3a72bdf94f07b845ea7ad1882f82a6526d2a3738f86fa09a99acf965873961025475eabf897319309c5d,0x3640a98eee338a8f23d1d4a9b1eee56f1394446a89e1f872e3e2a17782970c2afc67e4e86efa529ec9ad249ae2a9b9107e764ae97f7247e930a4521df361da840055c22c560828c,0x38e4e4ac734d8412a8175382a8778509cc4a8d369fc522311472cd1d85171785819f0838e0121330aff8f92f710a17556de278e73630c56762b3d3716774668fdb18ee63a59b90c,0xbf8a7b7b6fbaf247ff5536408b6528599cc56007dcf43487c003956c50a4996082e56a3b8ed28394498849c354093f6d7437b6f718fe52c8722241ff992a91c1f39f72a096e205]
private def qw : Array Nat := #[0xc6b09f90b54090f0aca08ae0b540b230949090107b40cc70c450ef30c9208030ca90fd70d07099c0b570e6e08f70ad30c060c6806a20b060cd30c920bf3080d07de0ed60e0d0b9108c60ee30a900cdf0ad50de00cb207430a4f0c6b07ff07d108c209ef0c920ac70d7c08f30cb2077f0b95,0xaf50e5d0741090a0d3f077d0de109e90bb40d4a0bdd093b08c20b790a9509ad07ab0ded0d5e09af06a30c5e0a700a210cce0e320e980cab07650c35061708cc0936092507c909290cd607cc0a650cbc0f150d8b0a56094c0db008f60efd08ec0b200b2605f90c650bbb106d0cdf0acf0aaf,0x7ed091f09470a0f09ee08c80d4b0b37067706cf0af50b4e08340baf0c8309e00c7e0e480e380ba9108c0d9a08880ba50b1d0d92095d0b7e082009a70acf097a0b7f08c50d920c2e0ec00e6d0b7c0a0b0e8e09a30b40073b0a210b65051e0d0a094108eb09520a650a8008d20ccf0b380a76,0xcaf0e610cd50ebd096b07a10a470e0d08f10a170bf711520b860c3d0b2209e007f80bc0064f0dd4060b0b3f0ca60d76088d09440aae0c8a08480d2a099709aa08710ab80c480a180c2b0e6605050bcb09710cd4086b0db50725064b0bf20b9b0c5d0b3b0e1d0c610c1d0d450c340c670b2d,0xc6c0d2a0a100b7b0d74094d0ad808890db00af50b480cdf08c20a9c0b7a09d806e509250b660c1f0d9807b20b02090508ce0b670d3f0aba09a608dc09c30768092e08cf0ad70a700d470e120a7e0846080e097c0ae60cf609f10f5e08d70b6d09f907510d820c360be90a770d9109ba108a,0xbb70da10ae80b74109206660dd407780df90a920ac50aee0d730a3c089208b1086e091c0d2a085f0a9908dc0aec0de90c8c0d900ef30b980c0a0eb109460c770cf7085709d70b7c0a760c550abf08210a740a3d0a4e0ac3070907ac0d1d0a140947097a0a9e0b0d0a35097c08810d8c0b68]
def armY377Result18to241422 (a : Fin 6) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 6) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 6, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result18to241422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical18to241422 (a : Fin 6) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result18to241422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result18to241422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical18to241422
end RectangularH3.Case3aD8Gale
