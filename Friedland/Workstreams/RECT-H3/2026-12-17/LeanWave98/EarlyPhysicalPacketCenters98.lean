import EarlyPureSlotLists98
import EarlyActualPlanLadder97

/-! One actual global packet center, slope order, and receiver direction on
the original raw label family. All labels are assigned by the same physical
route; only zero-size packets lack an active center. -/
namespace RectangularH3.EarlyTransport46

noncomputable section
variable {J I G : Type} {d : I → J} {M : I → Nat} {Q : J → G → Nat}
  {w : J → Nat} {ok : I → G → Prop}
variable {r : Nat}

abbrev PacketPhysical98 (plan : PurePlans98 d M Q w ok) :=
  Σ j : J, Σ p : (plan j).Packet, Fin ((plan j).sz p)

def packetPhysicalRoster98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) : PacketPhysical98 plan ≃ Fin r :=
  (Equiv.sigmaCongrRight (fun j => (plan j).addr)).trans
    ((receiverClassRoster96 Q).symm.trans
      ((classAllocation96 d M Q (fun j => (plan j).route)).trans raw))

theorem physical_packet_roster_marks98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (j : J) (t : (plan j).Packet)
    (k : Fin ((plan j).sz t)) :
    packetPhysicalRoster98 plan raw ⟨j,t,k⟩ =
      raw ⟨((plan j).src t).val,donorPacketCat97 (plan j) t k⟩ := by
  change raw ⟨(routedPacketLabel97 (plan j) ⟨t,k⟩).1.val,
    (routedPacketLabel97 (plan j) ⟨t,k⟩).2⟩ = _
  rw [donor_packet_cat_marks97]

def packetUnitCenter98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (u : PacketPhysical98 plan) : Fin r :=
  packetPhysicalRoster98 plan raw ⟨u.1,u.2.1,⟨0, Nat.zero_lt_of_lt u.2.2.isLt⟩⟩

def rawPacketCenter98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (l : Fin r) : ℂ :=
  ((packetUnitCenter98 plan raw ((packetPhysicalRoster98 plan raw).symm l)).val : ℂ)

def rawPacketOrder98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (l : Fin r) : Nat :=
  let u := (packetPhysicalRoster98 plan raw).symm l
  r * (packetUnitCenter98 plan raw u).val + u.2.2.val

def rawPacketDirection98 [DecidableEq G] (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (l : Fin r) : G → ℂ :=
  let u := (packetPhysicalRoster98 plan raw).symm l
  Pi.single ((plan u.1).dst u.2.1) 1

theorem packetUnitCenter_same98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (x y : PacketPhysical98 plan) :
    packetUnitCenter98 plan raw x = packetUnitCenter98 plan raw y ↔
      (⟨x.1,x.2.1⟩ : Σ j, (plan j).Packet) = ⟨y.1,y.2.1⟩ := by
  constructor
  · intro h
    let x' : PacketPhysical98 plan := ⟨x.1,x.2.1,⟨0,Nat.zero_lt_of_lt x.2.2.isLt⟩⟩
    let y' : PacketPhysical98 plan := ⟨y.1,y.2.1,⟨0,Nat.zero_lt_of_lt y.2.2.isLt⟩⟩
    have hxy : x' = y' := (packetPhysicalRoster98 plan raw).injective h
    have hp := congrArg (fun u : PacketPhysical98 plan =>
      (⟨u.1,u.2.1⟩ : Σ j, (plan j).Packet)) hxy
    exact hp
  · rintro h
    rcases x with ⟨j,p,k⟩
    rcases y with ⟨j',p',k'⟩
    have hJ : j = j' := congrArg Sigma.fst h
    subst j'
    have hP : p = p' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst p'
    rfl

theorem raw_packet_center_exact98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (u v : PacketPhysical98 plan) :
    rawPacketCenter98 plan raw (packetPhysicalRoster98 plan raw u) =
      rawPacketCenter98 plan raw (packetPhysicalRoster98 plan raw v) ↔
      (⟨u.1,u.2.1⟩ : Σ j, (plan j).Packet) = ⟨v.1,v.2.1⟩ := by
  simp only [rawPacketCenter98,Equiv.symm_apply_apply,Nat.cast_inj,Fin.val_inj]
  exact packetUnitCenter_same98 plan raw u v

theorem raw_packet_direction_exact98 [DecidableEq G] (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (u : PacketPhysical98 plan) :
    rawPacketDirection98 plan raw (packetPhysicalRoster98 plan raw u) =
      Pi.single ((plan u.1).dst u.2.1) 1 := by
  exact congrArg (fun q : PacketPhysical98 plan => Pi.single ((plan q.1).dst q.2.1) 1)
    ((packetPhysicalRoster98 plan raw).symm_apply_apply u)

theorem raw_packet_order_inside98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (j : J) (p : (plan j).Packet) :
    StrictMono (fun k : Fin ((plan j).sz p) =>
      rawPacketOrder98 plan raw (packetPhysicalRoster98 plan raw ⟨j,p,k⟩)) := by
  intro x y h
  have heq (u : PacketPhysical98 plan) :
      rawPacketOrder98 plan raw (packetPhysicalRoster98 plan raw u) =
        r * (packetUnitCenter98 plan raw u).val + u.2.2.val :=
    congrArg (fun q : PacketPhysical98 plan => r * (packetUnitCenter98 plan raw q).val + q.2.2.val)
      ((packetPhysicalRoster98 plan raw).symm_apply_apply u)
  change rawPacketOrder98 plan raw (packetPhysicalRoster98 plan raw ⟨j,p,x⟩) <
    rawPacketOrder98 plan raw (packetPhysicalRoster98 plan raw ⟨j,p,y⟩)
  rw [heq,heq]
  have hc : packetUnitCenter98 plan raw ⟨j,p,x⟩ = packetUnitCenter98 plan raw ⟨j,p,y⟩ := rfl
  rw [hc,Nat.add_lt_add_iff_left]
  exact h

theorem raw_packet_order_injective98 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) : Function.Injective (rawPacketOrder98 plan raw) := by
  intro x y he
  let U := (packetPhysicalRoster98 plan raw).symm
  let u := U x
  let v := U y
  have hsz (u : PacketPhysical98 plan) : (plan u.1).sz u.2.1 ≤ r := by
    let t : Fin ((plan u.1).sz u.2.1) ↪ Fin r :=
      ⟨fun k => packetPhysicalRoster98 plan raw ⟨u.1,u.2.1,k⟩, by
        intro i j h
        have hh := (packetPhysicalRoster98 plan raw).injective h
        exact Fin.ext (congrArg (fun k : PacketPhysical98 plan => k.2.2.val) hh)⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding t
  have hu := u.2.2.isLt.trans_le (hsz u)
  have hv := v.2.2.isLt.trans_le (hsz v)
  change r * (packetUnitCenter98 plan raw u).val + u.2.2.val =
    r * (packetUnitCenter98 plan raw v).val + v.2.2.val at he
  have hi : u.2.2.val = v.2.2.val := by
    have h := congrArg (· % r) he
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at h
    exact h
  have hc : packetUnitCenter98 plan raw u = packetUnitCenter98 plan raw v := by
    apply Fin.ext
    have h := congrArg (· / r) he
    have hr : 0 < r := by omega
    simp only [Nat.mul_add_div hr,Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv,add_zero] at h
    exact h
  have hp := (packetUnitCenter_same98 plan raw u v).mp hc
  have combine (u v : PacketPhysical98 plan)
      (hp : (⟨u.1,u.2.1⟩ : Σ j, (plan j).Packet) = ⟨v.1,v.2.1⟩)
      (hi : u.2.2.val = v.2.2.val) : u = v := by
    rcases u with ⟨j,p,k⟩
    rcases v with ⟨j',p',k'⟩
    have hJ : j = j' := congrArg Sigma.fst hp
    subst j'
    have hP : p = p' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    subst p'
    exact congrArg (fun z => (⟨j,p,z⟩ : PacketPhysical98 plan)) (Fin.ext hi)
  exact U.injective (combine u v hp hi)

#print axioms raw_packet_center_exact98
#print axioms raw_packet_order_injective98
end
end RectangularH3.EarlyTransport46
