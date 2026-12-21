import Target

namespace RectangularH3.SmallDeficit
open scoped Nat

/-- Exact H/T/P₀ arithmetical input to V18 §7.38's five-mark construction.
No Grassmannian/directness hypothesis is hidden in these inequalities. -/
theorem seven38_slots2258 {a b E : ℕ} (ha : 11≤a) (hb : 57≤b)
    (hlo : 2*L a b < E) (hhi : E≤3*b) :
    let B := b-5
    let H := E ⌈/⌉ B
    let P₀ := H+(H-1)*(5-H)
    let T := B/H
    3≤H ∧ H≤4 ∧ P₀=7 ∧ 13≤T ∧ 5≤T ∧ (a-1)*5≤(a-P₀)*T := by
  let B := b-5
  let H := E ⌈/⌉ B
  have hB : 0<B := by dsimp [B]; omega
  have hf : E≤4*B := by dsimp [B]; omega
  have hH4 : H≤4 := (ceilDiv_le_iff_le_mul hB).mpr (by simpa only [Nat.mul_comm] using hf)
  have hH3 : 3≤H := by
    by_contra h
    have hH2 : H≤2 := by omega
    have he : E≤2*B := by simpa only [Nat.mul_comm] using (ceilDiv_le_iff_le_mul hB).mp hH2
    unfold L at hlo
    dsimp [B] at he
    omega
  have hP : H+(H-1)*(5-H)=7 := by
    rcases (show H=3 ∨ H=4 by omega) with h|h <;> rw [h] <;> decide
  have hT : 13≤B/H := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<H)).2
    have hm : 13*H≤13*4 := Nat.mul_le_mul_left _ hH4
    dsimp [B]
    omega
  change 3≤H ∧ H≤4 ∧ H+(H-1)*(5-H)=7 ∧ 13≤B/H ∧ 5≤B/H ∧
    (a-1)*5 ≤ (a-(H+(H-1)*(5-H)))*(B/H)
  refine ⟨hH3,hH4,hP,hT,(by decide : 5≤13).trans hT,?_⟩
  rw [hP]
  have hlin : (a-1)*5≤(a-7)*13 := by omega
  exact hlin.trans (Nat.mul_le_mul_left _ hT)

#print axioms seven38_slots2258
end RectangularH3.SmallDeficit
