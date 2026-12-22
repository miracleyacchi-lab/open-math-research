import ThirdShortShiftPlan103

namespace RectangularH3.EarlyTransport46
variable {I J : Type} [DecidableEq J]

theorem third_short_shift_packet_fit106 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (P : J → Nat)
    (ok : I → I → Prop) (hOk : ∀ i, ok i (ρ i))
    (hP : ∀ j, P j=2 ∨ P j=3) (hM : ∀ i, 6≤M i) (j : J)
    (p : (thirdShortShiftPlan103 ρ M d P ok hOk hP hM j).val.Packet) :
    let L := (thirdShortShiftPlan103 ρ M d P ok hOk hP hM j).val
    d (ρ.symm (L.dst p)) = j ∧ L.sz p ≤ P j+1 := by
  intro L
  constructor
  · change d (ρ.symm (ρ p.1.val))=j
    rw [ρ.symm_apply_apply]
    exact p.1.prop
  · have hW := (thirdShortShiftPlan103 ρ M d P ok hOk hP hM j).prop p
    have hR := L.sizes p
    change L.sz p≤4 at hW
    rcases hP j with h | h
    · rcases hR with hR | ⟨_,hR⟩ <;> omega
    · omega

#print axioms third_short_shift_packet_fit106
end RectangularH3.EarlyTransport46

