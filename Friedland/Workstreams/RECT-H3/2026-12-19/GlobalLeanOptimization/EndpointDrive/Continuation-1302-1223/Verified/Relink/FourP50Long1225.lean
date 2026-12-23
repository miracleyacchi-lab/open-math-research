import P50RankTopScope1140
namespace RectangularH3.Backwards107
open scoped Nat

/-- The actual P50 four-axis cannot belong to c≤b+2: the exact
rank 2b in those two widths makes the already-cut middle-owner Spare
condition hold. No large historical four-axis geometry import. -/
theorem four_p50_long1225 {b c : ℕ} (hs : Strict 4 b c)
    (hp : scopeAfterFiveM181140 4 b c) : b+3≤c := by
  by_contra! hshort
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hc' : c=b+1 ∨ c=b+2 := by omega
  have hd : 4+b+c-2=b+c+2 := by omega
  have hpos : 0<b+c+2 := by omega
  have hr : expected 4 b c=2*b := by
    unfold expected
    rw [hd]
    apply Nat.le_antisymm
    · apply (_root_.ceilDiv_le_iff_le_mul hpos).mpr
      rcases hc' with h|h <;> rw [h] <;> nlinarith
    · by_contra! hh
      have hle : (4*b*c) ⌈/⌉ (b+c+2) ≤ 2*b-1 := by omega
      have hmul:=(_root_.ceilDiv_le_iff_le_mul hpos).mp hle
      have ha : 2*b-1+1=2*b := by omega
      rcases hc' with h|h <;> rw [h] at hmul <;>
        nlinarith [congrArg (fun n=>n*(b+c+2)) ha]
  have hSpare : allPencilSpareHit0243 4 b c := by
    right;right
    unfold Packet.Multi.Spare.Slice
    rw [hr, Nat.mul_div_left _ (by omega : 0<b)]
    unfold L
    omega
  have hin : allPencilSpareHit0243 ∈ p50ActualCutList1140 := by
    have hm : p50ActualCutList1140[20]'(by decide) ∈ p50ActualCutList1140 := List.getElem_mem _
    exact hm
  exact p50_scope_no_hit1140 hp _ hin hSpare

#print axioms four_p50_long1225
end RectangularH3.Backwards107
