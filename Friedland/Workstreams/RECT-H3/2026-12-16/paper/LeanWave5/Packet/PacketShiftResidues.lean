import PacketShiftSample
import PacketShiftGate

/-! # A genuine grid example in every nonzero rank class in the lower box -/
namespace RectangularH3.Packet.Shift.Sample

theorem representative {a i : ℕ} (ha : 13 ≤ a) (ha' : a ≤ 24) (hl : 0 < i) (hu : i < a) :
    ∃ b c, Strict a b c ∧ b ≤ 64 ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b ∧
      expected a b c % a = i ∧ GridSpan a b c (expected a b c) := by
  have hv := complete ha ha' hl hu
  have he : i-1+1 = i := by omega
  simp only [verify,he,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq,and_assoc] at hv
  obtain ⟨hab,hb,hbc,hup,hlo,hhi,hr,hcheck⟩ := hv
  let b := (atResidue a i).1
  let c := (atResidue a i).2.1
  have heq : expected a b c = Atlas.rank a b c := by
    rw [expected,Nat.ceilDiv_eq_add_pred_div]; rfl
  exact ⟨b,c,⟨by omega,hab,hbc,hup⟩,hb,hlo,hhi,
    by rw [heq]; exact hr,gate (by omega) (by omega) hcheck⟩

#print axioms representative
end RectangularH3.Packet.Shift.Sample
