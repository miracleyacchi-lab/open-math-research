import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 6) : Fin 37 := ⟨6+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x2e62476fcc799c1a862eac269c96eb6179fe92ec03801ed57d1b386a373be6e2d8323cf3d558fbf81fe284d31d9813ac6df94511db0c628f55564b1be3df3047c97cba46d9a01b7,0x285b992d5b41ab262609fdeefef268107b57ce2faf76f1353c66182f174a51b8f2ec99c2beb7bb889e015eee52212e8fc1916d2cb306629ae719d7d79216b31457cc2bf594d6a54,0x5c6ba4cdad1acc9d17be39a1d80ac680983468014b36b29d2dbac5ed05d5eb2d28e24092c3d5aae39b362d31157ab23135af5650ea1248bef11af6e7581f8f25d93e5bc0e67a6d,0x2c2dfa5aadf916ed5112e99fa822f7d25d861f0f62725cf96066567a2ab0ca718b6493978d4238c049af300045541a9e13e71c39c9cb92c8ccb5132a27a4ed9663d56ef4b20d153,0x1a2a626621157f774c8f6ca5fd9d1f45594e2c283db0c97cf1d8d81c422f9b5a00f141748404cf0ee502a0458a8e321233c65f33a252caa14724376930a8b941681acbc3ab1315f,0x6d2b881fa214c26f86d34d3148ea99ec6ab6c71ca21936c2d0894662966b0c5acc0bc8cffb67401979e1a8cab88a27fca21c81e52f4f9b5b899c2837889f45ca0ad142db01fef4]
private def qw : Array Nat := #[0xc220ac0102d07eb09740bb30d2409d0098609f70e240c280ea20c1d06330a2a07180cb2105b0cac0f21098c0d0d0a780c660d710b2d0c670a2607f60b360cb50dc40d1b08830ba80d7f0cf60c910b88095e0d9408750b0b09b407e10cc90b150c6608840ae60a3e07a60b150c3b0e6a07b9,0xbe60cba094e09f10abd0a9e0c270bc00bd50bb6098609410cc30d310ec20c720b300ead0ba80bdd0c7f097d080f0c7c07370bde0a0607a10d670b4d0c3109ad0dfa0bfb0a420d4c0be50e400a990a5c0cde0ac60873095b0b1711a60b270be00ad107cf10950c09089008fe0ae10a9a0828,0xc8f0c630ce909000be00a670b8b087c0f2408c40de0088709540ad607d10db00b200d20077c0e530b230a840d8b06390bad08060c990c520a8009de0cf108a40dca0d1b0b870fa80c4c0cea0ec90d320cd90bd70c560d0b08030a07070d0b690c970d0b0baa0c0f13150dd50b600e7e081b,0xa680a3706ec0e810c01097b0f9a0a9b0eb009ca0e1d0b8d0ef00aca0a460bf40c92058d082a06710c730ea40aa40a0009fb0aab0cdf0aea091a0c800ab609b509fb0e4209960a340b0307d20e0e0ab60bbe0b380ae9102c0b60078c0c650b0a08c208890ad909610c7707f80af80c8307cd,0xbde08c00a110afe060809a90ae30ac307cc0c1d0fb40ad40d5f0b4d0f2d0e4b0bf60edf0c420a3209a80ae80b8a098c0cd70b2909a40a800c430a3b0a5c0a1b06a4091f0cad0e3a0d6b089e06bf0f810f460e5e0c8b0c44086e08630abd07b30a2b0c2b0c8909110aff0b120aa106900d5e,0xaa409e00a070afb07010c1c0c360a020e2309eb07c90b36096908be07b90db308bf0a050f890cca090b0d6508910e200d210a2e0adf0c1e08340cdb08ce0ccc09410c83069909d10f3906f807c90bb80ac50bdf09b30ba2082a0b680a620c1a0cce098609f80abc0fd20aa10c600dbd0d71]
def armY377Result6to121422 (a : Fin 6) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 6) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 6, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result6to121422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical6to121422 (a : Fin 6) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result6to121422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result6to121422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical6to121422
end RectangularH3.Case3aD8Gale
