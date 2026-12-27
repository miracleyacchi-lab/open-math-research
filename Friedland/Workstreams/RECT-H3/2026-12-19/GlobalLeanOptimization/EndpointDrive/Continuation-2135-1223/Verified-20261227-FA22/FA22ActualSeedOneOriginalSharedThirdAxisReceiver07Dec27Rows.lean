import TheSevenOriginalFieldTestsAtTheOnlyNonprefixFA22ReceiverAndItsTrueSourceMarksDec26
import Mathlib.Tactic.FinCases
namespace RectangularH3.Backwards107.FA22.SplitOriginZ07
open Matrix RectangularH3.Packet RectangularH3.PaperPencil RectangularH3.PaperPencil.V24J1134 RectangularH3.Backwards107.V24J1007
open scoped BigOperators
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide⟩
def qWords : Array Nat := #[0x7c9aa17c9e29b4f6fff2ecb9d11c2119f1ac957c97fd3f99f63700b97e1314a,0x1000e93f73b2608ee58a7de6c1ae1f583060008fd2a37a2e51f9639c0ca9279774,0x4000011d7a33cd59b5457831f532d7af68b39b6f3ba27ef4a7e291cde2339448cfc5,0x1000000014d3408b1144d86e7c56c1370a9d6876d32e627984ede819c31f50f2bbcf5d5,0x40000000000b6f5d7c9d4dba05acf617c4981b1bbbc4a1660ebbb95bb700602ac25884934,0x10000000000000e91b86f30a3a64e03ee2b6c094136211cda575f98ff5c678c1139131a193e9,0x4000000000000002a02f243106d9a18f9d94429e349a1ed6bdd40abe939cad8941a959ba936ccc,0x1000000000000000000b16841a990e5dcfa934ae4430600e45397d76e9ae175e1a30cf4e925b565d8,0x400000000000000000001ebc871b63123d21334cd8c4fcee7cf8cbc0a8936627cbd90011ef088ae5bc7,0x100000000000000000000001656778a903716d5b7869de44657d1670e47bfabdf06c4d45eac6b089f94b3c,0x40000000000000000000000000eb6e179101580497da46d1074bae99eb47453dfa990c12a8cd6c92cd504573,0x10000000000000000000000000002bc617ed59baa7c889c445116a5ed785ef4b9d037ac4fd05eca3cd50e7e20ec,0x40000000000000000000000000000027c867d6828c902e9a39c0c5d97cdb23977dca03efbbc6702c8d98b1e2357c2,0x10000000000000000000000000000000038d4c92066e179ae49d78e8b3a3c970eccb10a8e1a9d40d303f5e838795ceac,0x400000000000000000000000000000000002b3ba545402c0593dc1b1a4f7624be23951b2fdb0394432619aec04d3e33e11,0x1000000000000000000000000000000000000021edac7bacf3049c1b3345525172ed1fbf1b2727cd4157613db113fdbad2bca,0x4000000000000000000000000000000000000000282b52a1ac6760050b14c434a5300e8a764085c7f7f358de83bedfa25a755a8,0x100000000000000000000000000000000000000000010cc1517a495132d5014ddc98095dce0bb448728103042a6e0c5f751a98f532,0x40000000000000000000000000000000000000000000028920ca898accc5c240c16afa3e3d53628b01f956a513ec418c701ccd7a6d5b,0x1000000000000000000000000000000000000000000000000d71a9a958995cae22d57d1a67990221e7881d5809ee7c44b6acfa47dfd82d6,0x400000000000000000000000000000000000000000000000003c776f1be9067a96970cbe1897ed2c5c94813764b5ac8d883aeb44269f1fa01,0x100000000000000000000000000000000000000000000000000002ac62ff045d8e66a2093fd283f80298beeff2039e469713b13849af35938874,0x400000000000000000000000000000000000000000000000000000035d7f1b6f1b2e61c5c5ca96843e6b8187b9145785de75e20b1ec879f603167e]
def bWords : Array Nat := #[0x1c9d18c57f0452c5e4b825ef296c5e7d070dff3d6833cb7eb277eb4aa5c0ba3,0x6ece00ac9041dc1ceed15cac4b15a9d5b8e754ca49c39edc226c08238936fe,0x796eb69deaf0d5c936048aab12e8bfd96001bea77d188a6578cc70d150c92f,0x12fa13581190253eb3f8e7580b8864cd158aa990145a19653d5f2185551c685,0x18e0d35127a4df66b72a8917f73e8cc23e465386735afa9999b37216ad255fb,0x343737ea17cba125e4601f7a6e9e39d8dd218c3358698dcb2649bc0f0538432,0x21801428c95cc7889bbf732aa48127fefa134d1335bef23d9fbe27c066488de,0x149e8e0f3daf1884fd904f5f245dbb31facc21dbe3c065f4e651d824c3c6711,0xf8490be52c7eaeee3b716e3cea43c092b326c5070b55438bb2845001047b6b,0x3d601059cd9906711513a1cebb835b2739615d06b08e58437dbddcb9f722300,0x326ad69ba9e5270939f0925f80b842c9d387441548755779b47ae38fb09eb15,0xf37e3036f1685b82edf76d590d9bb862618d791b34af7f5680779dac88b31,0xdbedbec8c30c009612187e382a9941a980d6b5867b1dcafde219c6a82b0ba7,0x229c52ca1f2379be712fd36ababad8ee1c20747ca62f39fcb842e66cb62f37f,0x25eabf694e10c66b70d95e096160e3f406636ac0863e81cb102d3a5abef919e,0x1b688db35ea933bfc0e467f0580dd733173015627b0e373b286591fd4dd0c8a,0xcb31ea4a00116b5d8ce26f323833c47656c11159532a89c819a58a71d99aea,0x2a40992bc48e0cf1b015f98ac4d6eda6c5f534de3daec4eb2ad78258441e6e,0x3b346ee3b74a235790f1246c921e7903521c720df5979fa38aee76628b989bb,0x10a640edc88b7f64a68387d14088d61d24e429638cdbd3a09aca7dd62895653,0xd3794cf7c2ac8de2d504d984e8fd9c5cc837303b3e19f9d4150e28b4034086,0x1f265d957789b50bbb80058ee6f8eea2684c58ca7aadc200c28862567154f5f,0x15b234d426d72f920d877b08adb677f13003cb7457c3f9e8b6195202f3aa6e9,0x2290b43a9e5848b0b053ddd7c1b25bf904ea8850d42a80bf5ddf6f2e13b548d,0x8cf81ad4b72c0c59685b351db84793a8f88ba8a83410eaa13678f4854d1528]

def siteOwn (i : Fin 13) : Fin 267 := mark22 7 (Fin.cast (by decide : 13 = ownerCount 7) i)
def sitePrev (i : Fin 12) : Fin 267 := mark22 6 (Fin.cast (by decide : 12 = ownerCount 6) i)
def joined (i : Fin 25) : Fin 267 := if h:i.val<13 then siteOwn ⟨i.val,h⟩ else sitePrev ⟨i.val-13,by omega⟩
def source : Matrix (Fin 48) (Fin 25) ringAt := fun x i => Z0 (joined i) x
def residue : Matrix (Fin 48) (Fin 25) κ := fun x i => (word10 Zorig (joined i).val x.val : Nat)
def qResid : Matrix (Fin 23) (Fin 48) κ := m10 qWords
theorem source_red : source.map red=residue := by
 ext x i
 change red ((word10 Zorig (joined i).val x.val:Nat):ringAt)=_
 exact map_natCast _ _
theorem all_three_pinned_field_identities :
 (m10 bWords:Matrix (Fin 25) (Fin 25) κ) * residue.submatrix (faPrefix1202 (by decide :25≤48)) id=1 ∧
 qResid.submatrix id (faSuffix1202 (by decide :25≤48))=1 ∧ qResid*residue=0 := by
 constructor
 · ext i j
   revert j
   fin_cases i <;> decide +kernel
 constructor
 · ext i j
   revert j
   fin_cases i <;> decide +kernel
 · ext i j
   revert j
   fin_cases i <;> decide +kernel
attribute [local irreducible] source residue qResid
theorem same_original_Z_marks_have_an_actual_complex_quotient_with_the_pinned_reduction :
 ∃ R:Matrix (Fin 23) (Fin 48) ringAt, R.map red=qResid ∧
 LinearMap.ker (R.map phys).mulVecLin=LinearMap.range (source.map phys).mulVecLin ∧
 R.map phys*(paperSelect1129 (K:=ℂ) (faSuffix1202 (by decide :25≤48)))ᵀ=1 := by
 obtain ⟨bi,free,kill⟩:=all_three_pinned_field_identities
 have d:((source.map red).submatrix (faPrefix1202 (by decide:25≤48)) id).det≠0 := by rw[source_red];exact rednonzero bi
 have zz:qResid*source.map red=0 := by rwa[source_red]
 obtain ⟨R,r,h,sec,_⟩:=actual_prefix_full1259 (by decide:25≤48) source qResid d free zz
 exact ⟨R,r,h,sec⟩
#check same_original_Z_marks_have_an_actual_complex_quotient_with_the_pinned_reduction
#print axioms same_original_Z_marks_have_an_actual_complex_quotient_with_the_pinned_reduction
end
end RectangularH3.Backwards107.FA22.SplitOriginZ07
