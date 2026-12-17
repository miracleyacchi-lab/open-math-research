import EarlyPureSlotLadderMatch98
import EarlyPureSlotLists98
import PacketReceiver

namespace RectangularH3.EarlyTransport46
open Packet
noncomputable section

variable {J I : Type} {a b c r : ℕ} {d : I → J} {M : I → Nat}
  {Q : J → Fin a → Nat} {w : J → Nat} {ok : I → Fin a → Prop}

theorem raw_ticket_ordinary100 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ Fin r) (g : Fin a) (j : J) (k : Fin (Q j g)) :
    rawSlotMiddle98 plan raw g ⟨j,k,0⟩ = rawSlotEvaluation98 plan raw g ⟨j,k,0⟩ := by
  unfold rawSlotMiddle98 rawSlotEvaluation98
  change raw (classAllocation96 d M Q (fun j => (plan j).route)
    ⟨(packetMiddleAddress98 (plan j) ⟨g,k⟩ 0).1,j,(packetMiddleAddress98 (plan j) ⟨g,k⟩ 0).2⟩) = _
  rw [packet_middle_ordinary98]

/-- A selected derivative ticket uses exactly the two original labels in
the checked ladder output, not merely some pair of its packet labels. -/
theorem raw_ticket_ladder_origin100 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ Fin r) (g : Fin a) (j : J) (k : Fin (Q j g)) (l : Fin (w j))
    (x f velocity : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (center : Fin r → ℂ) (order : Fin r → ℕ)
    (u : Σ p, Fin ((plan j).sz p)) (hu0 : u = (plan j).addr.symm ⟨g,k⟩)
    (dest : ∀ i : Fin ((plan j).sz u.1),
      velocity (raw ⟨((plan j).src u.1).val,donorPacketCat97 (plan j) u.1 i⟩) = axis g)
    (ladder : output y z order velocity
      (raw ⟨((plan j).src u.1).val,donorPacketCat97 (plan j) u.1 u.2⟩)
      (raw ⟨((plan j).src u.1).val,donorPacketCat97 (plan j) u.1
        (pureMiddleOffset98 (plan j) u l.succ)⟩) ∈ coreSpace x y z f center order velocity) :
    box (axis g) (y (rawSlotMiddle98 plan raw g ⟨j,k,l.succ⟩))
      (z (rawSlotEvaluation98 plan raw g ⟨j,k,l.succ⟩)) ∈
        coreSpace x y z f center order velocity := by
  subst u
  let u := (plan j).addr.symm ⟨g,k⟩
  have he : rawSlotEvaluation98 plan raw g ⟨j,k,l.succ⟩ =
      raw ⟨((plan j).src u.1).val,donorPacketCat97 (plan j) u.1 u.2⟩ := by
    have hu := donor_packet_cat_marks97 (plan j) u.1 u.2
    change (plan j).route ((plan j).addr u) = _ at hu
    rw [show (plan j).addr u = ⟨g,k⟩ from (plan j).addr.apply_symm_apply _] at hu
    exact congrArg (fun q : ClassSource96 d M j => raw ⟨q.1.val,q.2⟩) hu
  have hm : rawSlotMiddle98 plan raw g ⟨j,k,l.succ⟩ =
      raw ⟨((plan j).src u.1).val,donorPacketCat97 (plan j) u.1
        (pureMiddleOffset98 (plan j) u l.succ)⟩ :=
    congrArg (fun q : ClassSource96 d M j => raw ⟨q.1.val,q.2⟩)
      (donor_packet_cat_marks97 (plan j) u.1 (pureMiddleOffset98 (plan j) u l.succ))
  rw [he,hm]
  unfold output at ladder
  rw [dest u.2,dest (pureMiddleOffset98 (plan j) u l.succ),ite_self] at ladder
  exact ladder

#print axioms raw_ticket_ordinary100
#print axioms raw_ticket_ladder_origin100
end
end RectangularH3.EarlyTransport46
