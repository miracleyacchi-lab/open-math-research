import EarlyPhysicalPacketCenters98

/-! The literal packet-center hypotheses of the ladder, derived on the
actual donor embedding from the single class-tagged physical roster. -/
namespace RectangularH3.EarlyTransport46
open Packet
noncomputable section
variable {J I G : Type} {d : I → J} {M : I → Nat} {Q : J → G → Nat}
  {w : J → Nat} {ok : I → G → Prop} {p r : Nat}

theorem plan_center_geometry99 [DecidableEq G] (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ≃ Fin r) (j : J) (t : (plan j).Packet)
    (sz : p+1 = (plan j).sz t) :
    let loc (i : Fin (M ((plan j).src t).val)) := raw ⟨((plan j).src t).val,i⟩
    let cat := planLadderCat97 (plan j) t sz
    (∀ i k, rawPacketCenter98 plan raw (loc (cat i)) =
      rawPacketCenter98 plan raw (loc (cat k))) ∧
    (∀ l i, rawPacketCenter98 plan raw (loc l) = rawPacketCenter98 plan raw (loc (cat i)) →
      l ∈ Set.range cat) ∧
    StrictMono (fun i => rawPacketOrder98 plan raw (loc (cat i))) ∧
    (∀ i, rawPacketDirection98 plan raw (loc (cat i)) = Pi.single ((plan j).dst t) 1) := by
  let loc (i : Fin (M ((plan j).src t).val)) := raw ⟨((plan j).src t).val,i⟩
  let cat := planLadderCat97 (plan j) t sz
  let U := packetPhysicalRoster98 plan raw
  have hloc (i : Fin (p+1)) : loc (cat i) = U ⟨j,t,finCongr sz i⟩ :=
    (physical_packet_roster_marks98 plan raw j t (finCongr sz i)).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro i k
    change rawPacketCenter98 plan raw (loc (cat i)) = rawPacketCenter98 plan raw (loc (cat k))
    rw [hloc,hloc]
    exact (raw_packet_center_exact98 plan raw _ _).mpr rfl
  · intro l i h
    change rawPacketCenter98 plan raw (loc l) = rawPacketCenter98 plan raw (loc (cat i)) at h
    rw [hloc,← U.apply_symm_apply (loc l)] at h
    have hcast := (raw_packet_center_exact98 plan raw (U.symm (loc l)) ⟨j,t,finCongr sz i⟩).mp h
    have hchoose : ∃ k, U.symm (loc l) = ⟨j,t,k⟩ := by
      generalize hh : U.symm (loc l) = u at hcast ⊢
      rcases u with ⟨j',t',k⟩
      have hj : j' = j := congrArg Sigma.fst hcast
      subst j'
      have ht : t' = t := eq_of_heq (Sigma.mk.inj_iff.mp hcast).2
      subst t'
      exact ⟨k,rfl⟩
    obtain ⟨k,hk⟩ := hchoose
    let q := (finCongr sz).symm k
    have hq : loc (cat q) = loc l := by
      rw [hloc,Equiv.apply_symm_apply,← hk,U.apply_symm_apply]
    exact ⟨q,eq_of_heq (Sigma.mk.inj_iff.mp (raw.injective hq)).2⟩
  · intro i k h
    change rawPacketOrder98 plan raw (loc (cat i)) < rawPacketOrder98 plan raw (loc (cat k))
    rw [hloc,hloc]
    apply raw_packet_order_inside98 plan raw j t
    exact h
  · intro i
    change rawPacketDirection98 plan raw (loc (cat i)) = _
    rw [hloc]
    exact raw_packet_direction_exact98 plan raw _

#print axioms plan_center_geometry99
end
end RectangularH3.EarlyTransport46
