import EarlyWeightedFrame96
import EarlyLadderRoster97
import Mathlib.Order.Fin.Basic

/-! SECOND_GAP §1: derive the exact middle/evaluation labels in each
occupied slot from physical consecutive packet offsets, with no separate
list of geometry labels or general-position claim. -/
namespace RectangularH3.EarlyTransport46

/-- Slot weight 0 is the ordinary label; positive weights use the
first w labels other than the evaluation, in packet offset order. -/
def pureMiddleOffset98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (u : Σ p, Fin (plan.sz p)) (k : Fin (w+1)) : Fin (plan.sz u.1) :=
  if k.val = 0 then u.2 else
    ⟨if k.val-1 < u.2.val then k.val-1 else k.val, by
      have h := u.2.isLt
      have hw := k.isLt
      rcases plan.sizes u.1 with hh|hh
      · omega
      · have hn := hh.1
        split <;> omega⟩

theorem pureMiddleOffset_injective98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (u : Σ p, Fin (plan.sz p)) : Function.Injective (pureMiddleOffset98 plan u) := by
  intro k l heq
  have h := congrArg Fin.val heq
  have hv (t : Fin (w+1)) : (pureMiddleOffset98 plan u t).val =
      if t.val = 0 then u.2.val else if t.val-1 < u.2.val then t.val-1 else t.val := by
    unfold pureMiddleOffset98
    split <;> simp_all
  rw [hv,hv] at h
  apply Fin.ext
  split at h <;> split at h <;> (repeat' split at h) <;> omega

/-- Actual receiver addresses of the selected earlier middle label and
the associated evaluation label, not positions chosen independently. -/
def packetMiddleAddress98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (v : Σ g, Fin (Q g)) (k : Fin (w+1)) : Σ g, Fin (Q g) :=
  let u := plan.addr.symm v
  plan.addr ⟨u.1,pureMiddleOffset98 plan u k⟩

theorem packet_middle_receiver98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (v : Σ g, Fin (Q g)) (k : Fin (w+1)) :
    (packetMiddleAddress98 plan v k).1 = v.1 := by
  let u := plan.addr.symm v
  have hx : (plan.addr u).1 = v.1 := congrArg Sigma.fst (plan.addr.apply_symm_apply v)
  exact ((plan.address u.1 (pureMiddleOffset98 plan u k)).1).trans
    (((plan.address u.1 u.2).1).symm.trans hx)

theorem packet_middle_origin98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (v : Σ g, Fin (Q g)) (k : Fin (w+1)) :
    (plan.route (packetMiddleAddress98 plan v k)).1 = (plan.route v).1 := by
  let u := plan.addr.symm v
  have hx : (plan.route (plan.addr u)).1 = (plan.route v).1 :=
    congrArg (fun x => (plan.route x).1) (plan.addr.apply_symm_apply v)
  exact (plan.origin u.1 _).trans ((plan.origin u.1 u.2).symm.trans hx)

theorem packet_middle_ordinary98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (v : Σ g, Fin (Q g)) :
    packetMiddleAddress98 plan v 0 = v := by
  unfold packetMiddleAddress98 pureMiddleOffset98
  simp

private theorem sigmaFinValueExt98 {A : Type} {n : A → Nat}
    (u v : Σ a, Fin (n a)) (h₁ : u.1 = v.1) (h₂ : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨a,k⟩
  rcases v with ⟨b,l⟩
  change a = b at h₁
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext h₂)

theorem occupied_middle_distinct98 {I G : Type} {S : I → Nat} {Q : G → Nat} {w : Nat}
    {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (g : G) {e : Nat} (he : 0 < e) (hS : 2*w+1 ≤ e)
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
  have hb : plan.sz u.1 ≤ e := by
    rcases plan.sizes u.1 with hh|hh
    · omega
    · have h := hh.2
      omega
  let v' : Fin (plan.sz u.1) := v.2.cast (congrArg plan.sz hpack).symm
  have hval : v'.val = v.2.val := rfl
  have hUV : u.2 = v' :=
    packetModulo_injective he hb (plan.start u.1) (by
      apply Fin.ext
      have hs := congrArg Fin.val hslot
      change i.val % e = j.val % e at hs
      simpa only [hi,hj,← hpack,hval] using hs)
  have huv : u = v := sigmaFinValueExt98 u v hpack ((congrArg Fin.val hUV).trans hval)
  have hIJ : i = j := by
    have hp : (⟨g,i⟩ : Σ g, Fin (Q g)) = ⟨g,j⟩ := plan.addr.symm.injective huv
    exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  subst j
  refine ⟨rfl,pureMiddleOffset_injective98 plan u ?_⟩
  have hm : (⟨u.1,pureMiddleOffset98 plan u k⟩ : Σ t, Fin (plan.sz t)) =
      ⟨u.1,pureMiddleOffset98 plan u l⟩ := plan.addr.injective hmid
  exact eq_of_heq (Sigma.mk.inj_iff.mp hm).2

#print axioms occupied_middle_distinct98
end RectangularH3.EarlyTransport46
