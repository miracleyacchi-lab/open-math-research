import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 6) : Fin 37 := ⟨24+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x13631eb4ad9a28a029759b0374c0cdd2ccfb2fb3f990f5d78359bbe7a516744bba3219da8dd7af3146ee8318d0bcce259ba418101c262daa24ce8e4203ce3e689a5c4de8cf8bc59,0x1b3381079f94f4f6b4258931896f3c286ee680353063075c46d294000aa5800cbc631b499295d4a1f8602e79c57db202279803a3c4831931136e7483d68edbe33e5017c2cc90045,0x1757903ec858e51e80ee2be370927c91155033ebca47d0d4a9f4ee13a6bd504cb3331ba6680a66bc5882cb9905b63a06d45fb89282eecd678c2aad49130bedfbcb9aaa05629d2fb,0x916c0489a9a1d3208707af0c2a902ab3535982f5b6b4ed80fb4bbd1fdf1acfa168b9b4bc984a38bebf3738eb8fd3949d250b987e4938aa1ee8dc393fafbf19ec005613201a3042,0x23704799e054d873e99729716e622e32622b876747e9d2242e8446e952e69346165e002b8a380209b7e03091bbddda692669ca5a572e320688466e28835f43083b2e5f4a1b55b4e,0x463290a8d36af92cfdfe90116641cb7a02cc197a4539c93469c898ab75908ecc4799f338e126e699181b7e5e482ad7998b8dc38496c776b3bcaa2461fecf25cc69ef3e0da8948f]
private def qw : Array Nat := #[0xba209f307280c850f430a390e720ff809050b7c06d50a7507cb09790b20090b0c89091b09d90a560bc20db10b11094f0a270c020a820c580a0f0b3b0ee3087407280be006640dc509890cf80cf00c970a8007fc09e00e48075d0e130b3f0c5e0afc06b80a5c0b7a0b8808fc0e3d0c9f0a87,0xc9f0bb00ac909ba0fa908e60c710d7c0d2109e90b1c080f0cf90cee0d910ed507d70a1f0b1a0cad0a6c0c650c470de60c2a0d390d660ac809300dea0e6d0e4f0cab0be408200be30b3709540c0f087c0a9b08e50a780a7a0d930d8109b00b1109bf0ec409f20ca80bb608c80e3f0ac70bd9,0x8be06290b900b6e0b3107fc0af709fa06210de10a620daa08c00baa0c0f071d0e7d0d5d0d0609d309520abe0a330f0a0b0507890cdf0bb40b720a340edb0bf0092c0d9f0b540a960b510d030be00c4509800a5509070ddd0a2e0d320a320c34097e0a2608a10bd0074308360c420f5b0cdb,0xc6f0d6d09ff09ab0bcb0c720a0b0d5809990da50ded074e0a7e0b6d10080dbc0abf0cdb05370c0409c80a4609100796084709550efa07c00a990bd40b71083f0b310ad40f0709d20bb70b110f580a840c3c0a7409a50c420e860e3809d9083208e70b27088109af0d4e0a850a9608600ad2,0x7280ae50b720e1b0a3e09be07210af308d809fb09f209920ca10d0c0d8b081f0a810c360d820d800b7c114a08f90a94081607080db809db0a880a810c260b9e0c13076c0e3908f007380bda09c80b9c0ba60b960d060aa50988084a08340ae5084c09950c7f08f90a1f08ae05b20b0b0e64,0xb240b400c2d09ca0ac00ca4077d0c380b3f0c5a0d860ba007b30a5b0d1506410a1508500baa0bd80d560a570b97101e097709560c910c0a07550855084c097b0ad708fe0bf4076d0ba408ea09740bcf09c408e20c3c0beb07470edd089407680aa3101e0bef0c2d07470b4309250aa30959]
def armY377Result24to301422 (a : Fin 6) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 6) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 6, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result24to301422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical24to301422 (a : Fin 6) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result24to301422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result24to301422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical24to301422
end RectangularH3.Case3aD8Gale
