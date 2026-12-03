import Mathlib

/- Arithmetic candidates only. Not a formalization of the entire forest proof. -/
namespace Erdos1052PacketRatio

theorem five_budget_no_small_prefix :
    (921600 : ℚ) / 765049 < (32 / 25) * (24 / 25) := by norm_num

theorem five_budget_b4_prefix :
    (3840 : ℚ) / 3059 < (32 / 25) * (624 / 625) ∧
    (480 : ℚ) / 377 < (32 / 25) * (624 / 625) := by norm_num

theorem positive_packet_aggregate_gap :
    let A : ℚ := (1024 / 625) * (24 / 25)
    let B : ℚ := (4096 / 3125) * (24 / 25)
    A ^ 2 > 13 / 8 ∧ A * B > 13 / 8 ∧ B ^ 3 > 13 / 8 := by norm_num

#print axioms five_budget_no_small_prefix
#print axioms five_budget_b4_prefix
#print axioms positive_packet_aggregate_gap
end Erdos1052PacketRatio
