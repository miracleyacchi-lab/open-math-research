import FourInteriorParameter0812

namespace RectangularH3.Backwards107

/-- The two actual Spare orientations on a genuine four-axis interior
with d≥2 have no hidden additional coverage: their exact test reduces
to divisibility of E by four. -/
theorem four_spare_divisor_iff0933 {b c d q : ℕ}
    (hs : Strict 4 b c) (hd : 2≤d) (hdb : d+3≤b)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=2*b-d) (hr : expected 4 b c=2*b+d)
    (hc : c=b+2+d+q) :
    (Packet.Multi.Spare.Slice 4 b c (expected 4 b c) ∨
      Packet.Multi.Spare.Slice b 4 c (expected 4 b c)) ↔
    deficit 4 b c%4=0 := by
  have hL : L 4 b=b+2 := by unfold L; omega
  have hex : deficit 4 b c≠L 4 b := by rw [he,hL]; omega
  have hEp : 0<deficit 4 b c := by omega
  have hER : deficit 4 b c+expected 4 b c=4*b := by omega
  have hM := congrArg (fun n : ℕ => n%4) hER
  rw [Nat.add_mod, Nat.mul_mod_right] at hM
  have hmods : expected 4 b c%4=0 ↔ deficit 4 b c%4=0 := by
    constructor
    · intro h
      simpa [h] using hM
    · intro h
      simpa [h] using hM
  have hRmod : expected 4 b c%b=d := by
    rw [hr,show 2*b+d=d+2*b by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : d<b)]
  rw [spare_top_axes_iff0338 hs htop hex]
  have hu := Nat.mod_lt (expected 4 b c*L 4 b) hEp
  have hLB : deficit 4 b c≤L b c := by unfold L; omega
  have hLC : L 4 c=c+2 := by unfold L; omega
  constructor
  · intro h
    by_contra! hn
    have hnR : 1≤expected 4 b c%4 := by
      have hz : expected 4 b c%4≠0 := fun hz => hn (hmods.mp hz)
      omega
    rcases h with h|h
    · have hle := Nat.mul_le_mul_right (L b c) hnR
      rw [one_mul] at hle
      omega
    · have hle := Nat.mul_le_mul_right (c+2) hd
      rw [hRmod,hLC] at h
      omega
  · intro h
    left
    rw [hmods.mpr h,zero_mul]
    exact Nat.zero_le _

#print axioms four_spare_divisor_iff0933
end RectangularH3.Backwards107
