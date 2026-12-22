import EarlyPurePhysicalSupport98

namespace RectangularH3.EarlyTransport46

private theorem sigmaFinValueExt103 {A : Type} {n : A → Nat}
    (u v : Σ a, Fin (n a)) (h₁ : u.1 = v.1) (h₂ : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨a,k⟩
  rcases v with ⟨b,l⟩
  change a = b at h₁
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext h₂)

theorem occupied_middle_distinct_actual103 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (g : G) {e : Nat} (he : 0 < e) (hS : ∀ p : plan.Packet, plan.dst p = g → plan.sz p ≤ e)
    (i j : Fin (Q g)) (k l : Fin (w+1))
    (hslot : receiverSlot he i = receiverSlot he j)
    (hmid : packetMiddleAddress98 plan ⟨g,i⟩ k = packetMiddleAddress98 plan ⟨g,j⟩ l) :
    i = j ∧ k = l := by
  let u := plan.addr.symm ⟨g,i⟩
  let v := plan.addr.symm ⟨g,j⟩
  have hMM : (⟨u.1,pureMiddleOffset98 plan u k⟩ : Σ t, Fin (plan.sz t)) =
      ⟨v.1,pureMiddleOffset98 plan v l⟩ := plan.addr.injective hmid
  have hpack := (Sigma.mk.inj_iff.mp hMM).1
  have hi : i.val = (plan.start u.1) + u.2.val := by
    have h := (plan.address u.1 u.2).2
    exact ((congrArg (fun x : Σ g, Fin (Q g) => x.2.val)
      (plan.addr.apply_symm_apply ⟨g,i⟩)).symm).trans h
  have hj : j.val = (plan.start v.1) + v.2.val := by
    have h := (plan.address v.1 v.2).2
    exact ((congrArg (fun x : Σ g, Fin (Q g) => x.2.val)
      (plan.addr.apply_symm_apply ⟨g,j⟩)).symm).trans h
  have hdst : plan.dst u.1 = g :=
    ((plan.address u.1 u.2).1).symm.trans
      (congrArg Sigma.fst (plan.addr.apply_symm_apply ⟨g,i⟩))
  have hb : plan.sz u.1 ≤ e := hS u.1 hdst
  let v' : Fin (plan.sz u.1) := v.2.cast (congrArg plan.sz hpack).symm
  have hval : v'.val = v.2.val := rfl
  have hUV : u.2 = v' :=
    packetModulo_injective he hb (plan.start u.1) (by
      apply Fin.ext
      have hs := congrArg Fin.val hslot
      change i.val % e = j.val % e at hs
      simpa only [hi,hj,← hpack,hval] using hs)
  have huv : u = v := sigmaFinValueExt103 u v hpack ((congrArg Fin.val hUV).trans hval)
  have hIJ : i = j := by
    have hp : (⟨g,i⟩ : Σ g, Fin (Q g)) = ⟨g,j⟩ := plan.addr.symm.injective huv
    exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  subst j
  refine ⟨rfl,pureMiddleOffset_injective98 plan u ?_⟩
  have hm : (⟨u.1,pureMiddleOffset98 plan u k⟩ : Σ t, Fin (plan.sz t)) =
      ⟨u.1,pureMiddleOffset98 plan u l⟩ := plan.addr.injective hmid
  exact eq_of_heq (Sigma.mk.inj_iff.mp hm).2


#print axioms occupied_middle_distinct_actual103
end RectangularH3.EarlyTransport46

