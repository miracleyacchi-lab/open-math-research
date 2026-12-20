import ThirdOfficialAfterPencilSpare
namespace RectangularH3.EarlyTransport46
open scoped Nat
theorem third_double_middle_rank_next {a : ℕ} (ha : 4≤a) :
    expected a (2*a+1) (3*a+2)=a*(a+1)+1 := by
  unfold expected
  rw [show a+(2*a+1)+(3*a+2)-2=6*a+1 by omega]
  apply (ceil_eq_iff (by omega : 0<6*a+1)
    (by omega : 0<a*(a+1)+1)).mpr
  have hd : a*(2*a+1)*(3*a+2)=(6*a+1)*(a*(a+1))+a := by ring
  rw [hd,Nat.add_sub_cancel,show (6*a+1)*(a*(a+1)+1)=(6*a+1)*(a*(a+1))+(6*a+1) by ring]
  omega
theorem third_double_middle_slice_next {a : ℕ} (ha : 4≤a) :
    Packet.Multi.Spare.Slice a (2*a+1) (3*a+2)
      (expected a (2*a+1) (3*a+2)) := by
  unfold Packet.Multi.Spare.Slice
  have hq : (a*(a+1)+1)/a = a+1 := by
    rw [Nat.add_comm (a*(a+1)) 1, Nat.add_mul_div_left 1 (a+1) (by omega : 0 < a),
      Nat.div_eq_of_lt (by omega : 1 < a), Nat.zero_add]
  rw [third_double_middle_rank_next ha,hq,
    show L (2*a+1) (3*a+2)=5*a+1 by unfold L; omega]
  apply le_of_eq
  ring
theorem third_double_middle_actual_grid_next {a : ℕ} (ha : 4≤a) :
    GridSpan a (2*a+1) (3*a+2) (expected a (2*a+1) (3*a+2)) := by
  have hup : 3*(2*a)≤(a-1)*((2*a+1)-1) := by
    rw [Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs : Strict a (2*a+1) (3*a+2) :=
    ⟨ha,by omega,by omega,by
      change 3*a+2 < (a-1)*((2*a+1)-1)
      omega⟩
  exact Packet.Multi.Spare.grid_slice hs (.inl (third_double_middle_slice_next ha))
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
set_option maxRecDepth 30000 in
theorem third_g9_55_111_new_next :
    ¬ finiteNegative387HitNext 55 111 167 ∧ ¬ thirdMatchingResidueHitNext 55 111 167 ∧
    ¬ thirdPencilHitNext 55 111 167 ∧
    (55*111-expected 55 111 167 = 21*(164-21+1)) := by
  change ¬ (167=55+111+1 ∧ (55,111) ∈ RectangularH3.ThirdGapRecovered.historicalNegative) ∧
    ¬ (167=55+111+1 ∧ (55*111 % ((55+111-2)+(55+111+1)) ≤ 2 ∨
      55*111 % ((55+111-2)+(55+111+1)) + 1 = (55+111-2)+(55+111+1))) ∧
    ¬ (167=55+111+1 ∧ ShortPencil.Wide.Certified 55 111 167) ∧ _
  decide +kernel
end RectangularH3.Backwards107
