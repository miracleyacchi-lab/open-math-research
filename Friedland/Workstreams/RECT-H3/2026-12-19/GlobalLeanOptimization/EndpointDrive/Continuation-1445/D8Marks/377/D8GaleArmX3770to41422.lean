import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 4) : Fin 12 := ⟨0+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x191d3e2ebfbda8e3e11fdbea5a025f1303a9f05dc30286a5ea4bda739becedeaedcce6d338208ae1c41c72479a784443a08073abd83cfa77c2ab843a0d8107f22124e75ebef616,0x8fc616b3c37d599920a4c3339014ee180afd5efe93813d7776b323414994894b1c6dd7944db3ee628e91962dafe41543c6c0fee4f1bf69955329ca355558b7b8acffe0aa914f78,0x96324bd248fd072acec21cde4c0ed84a822eebc6f698f295cf9694c7048e276af7dc00a93b778a45f30d9945ac55c7cc6991af98dc980c06a5be4ed5a41560df4ec138cce8c95f,0x2f3014c4dbdf5e51476e4fe2943c9fb227cebbc76d848f4968850b58e2a6cee7fcbe5867401f6c64f8c7d79dc99935330e225f39e5502350a9debbe2b36083c247979a51fd25897]
private def qw : Array Nat := #[0x267c258721e11f8727aa2f5426762a3723a62ac029662cd3245a2c0a319223fa28c72af6267029a0260f27e42bf7314523032c5523cb252d27d430bf2895298b2ac1291f233922f72933281d1fe9282e28e229652deb2b0826582c8926e9257e29e428d42076289b277826d6235b29783009,0x219c1f9d294d27f128cf21db2c262924284b1ea82b182a0222cb2934328925aa25f924c52b2f2c5524ec29b62a102676238f220c2240225f26b129af2ee728bc266828e72b1b233a3248274224e029e126712a202ba1236e2450201b266a2d2e29a725bf2ac42a492bcf20543055270927e9,0x2642288c325029ae2a2b22d723da21dd25ec302e2c5629ea22db25ae205f259a2a8d26912abb283427d425ba224325b823bf28a427e0250f29ec271c292429612844281a234525222762273628162b2225182a0627bc2806211825e6213426e42f802b832e5b1cbd280b2d4722d92b30289d,0x2a1227c2272a2a0b29f7265724d92a782b5d26972f83294f250f29c82c3f239f1c3727a12814290d2f02285d211e369426022e402de92ed61ab3244b242a276025e8230b25322d1b282a2bc321fb24e52c342ac41fd8299a23ee239c2544278925bd2704338a27e1294f26b923f12dfe2ee8]
def armX377Result0to41422 (a : Fin 4) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 4) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 4, (∑ j, yn 377 j * nWordCached1445 (armSlot1422 a).succ j) =
      pack pairBase (List.ofFn (armX377Result0to41422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_x377_physical0to41422 (a : Fin 4) :
    ∀ k, (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv ((armSlot1422 a).succ,j)) k) =
      (armX377Result0to41422 a k : ZMod 1009) :=
  actual_xarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armX377Result0to41422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_x377_physical0to41422
end RectangularH3.Case3aD8Gale
