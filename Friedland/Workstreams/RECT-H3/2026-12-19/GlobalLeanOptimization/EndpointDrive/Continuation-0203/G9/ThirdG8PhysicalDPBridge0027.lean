import ThirdG8DPLocalState0027
import ThirdG8GuardedCharges2342

namespace RectangularH3.ThirdG9

/-- Numeric readback of one checked actual tag into the state recurrence.
No count of residual labels substitutes for the rank-cap input: selected
old-plus-gain comes from the original orthogonal spans. -/
theorem g8_dp_local_of_guarded_charge0027 (x : G8DPStep0027) (r old : ℕ)
    (hOld : old ≤ r) (hGain : x.gain ≤ 2)
    (hSel : x.selected = true → old+x.gain ≤ r)
    (hCharge : x.charge = g8PhysicalCharge2342 r old x.gain) :
    let old' := old + if x.selected then x.gain else 0
    G8LocalBookState0027 x old (r-old) old' (r-old') := by
  dsimp only
  cases he : x.selected with
  | false =>
    simp only [G8LocalBookState0027,he,Bool.false_eq_true,if_false,Nat.add_zero,and_true]
    rw [hCharge]
    unfold g8PhysicalCharge2342
    split_ifs <;> omega
  | true =>
    unfold G8LocalBookState0027
    rw [if_pos he]
    change x.gain ≤ 2 ∧ x.gain ≤ r-old ∧
      old+g8EffectiveFee0027 (r-old) x.gain ≤ x.charge ∧
      old + x.gain = old + x.gain ∧
      r-(old+x.gain) = r-old-x.gain
    have hCap := hSel he
    refine ⟨hGain,by omega,?_,rfl,by omega⟩
    rw [hCharge]
    unfold g8PhysicalCharge2342 g8EffectiveFee0027
    split_ifs <;> omega

/-- An entire physical label list with exact old-rank steps therefore
supplies the DP budget. The hypotheses explicitly require each charge
to be read from its real guarded stratum and each old rank transition
to come from the same ordered donor fibre. -/
theorem g8_dp_le_literal_readback0027 (r : ℕ) (steps : List G8DPStep0027) (p : ℕ → ℕ)
    (hStart : p 0=0)
    (hData : ∀ j : Fin steps.length, let x := steps[j.val];
      p j.val ≤ r ∧ x.gain ≤ 2 ∧ (x.selected = true → p j.val+x.gain ≤ r) ∧
      x.charge = g8PhysicalCharge2342 r (p j.val) x.gain ∧
      p (j.val+1) = p j.val + if x.selected then x.gain else 0) :
    g8RankDP0027 (steps.map G8DPStep0027.selected) r ≤ (steps.map G8DPStep0027.charge).sum := by
  have hb := g8_dp_le_indexed_statebook0027 steps p (fun j => r-p j) (by
    intro j
    obtain ⟨hOld,hG,hSel,hC,hn⟩ := hData j
    rw [hn]
    exact g8_dp_local_of_guarded_charge0027 _ r _ hOld hG hSel hC)
  simpa only [hStart,Nat.zero_mul,Nat.sub_zero,Nat.zero_add] using hb

#print axioms g8_dp_local_of_guarded_charge0027
#print axioms g8_dp_le_literal_readback0027
end RectangularH3.ThirdG9
