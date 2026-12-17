import FourierMainLiteral131
import FourierRadialCount130

/-! The exact cardinalities of the floor-selected owners and added genuine
radials; no enumeration of frequencies or exceptional dimensions. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators Nat
open RectangularH3.Fourier129
noncomputable section

theorem marked_card131 {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) :
    (marked129 m n).card = n := by
  have hs (i : Fin m) : (if floorWord m n i.val ≠ 0 then 1 else 0) = floorWord m n i.val := by
    have h := floorWord_le_one (j := i.val) hm hn
    split <;> omega
  calc
    (marked129 m n).card = ∑ i : Fin m, (if floorWord m n i.val ≠ 0 then 1 else 0) := by
      rw [marked129, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ i : Fin m, floorWord m n i.val := Finset.sum_congr rfl (fun i _ => hs i)
    _ = n := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := floorWord_window_eq (n := n) hm 0 m
      simp only [zero_add, zero_mul] at h
      have hz : (0 : ℕ) ⌈/⌉ m = 0 :=
        Nat.eq_zero_of_le_zero ((ceilDiv_le_iff_le_mul hm).2 (Nat.zero_le _))
      rw [h,hz,Nat.sub_zero]
      apply le_antisymm ((ceilDiv_le_iff_le_mul hm).2 le_rfl)
      exact Nat.le_of_mul_le_mul_left ((ceilDiv_le_iff_le_mul hm).1 le_rfl) hm

theorem mainMarked_card131 {m n : ℕ} (hm : 0 < m) (hn : n ≤ m) :
    Fintype.card (MainMarked m n) = n := by
  change Fintype.card {i : Fin m // i ∈ marked129 m n} = n
  rw [Fintype.card_coe,marked_card131 hm hn]

theorem mainOwner_card131 {O : Type*} [Fintype O] {p s : ℕ}
    (hp : 0 < p) (hs : s ≤ p) :
    Fintype.card (MainOwner O p s) = (Fintype.card O + 1)*p+s := by
  simp only [MainOwner,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,mainMarked_card131 hp hs]
  rw [add_mul,one_mul]
  omega

#print axioms marked_card131
#print axioms mainOwner_card131
end
end RectangularH3.FortyEight.Fourier.Main
