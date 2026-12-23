import WidthStableRank1225
namespace RectangularH3.WidthStep
open scoped Nat

/-- The exact rank formula on four prospective short rays;
this removes all spurious base obligations before the physical width
exception is applied. -/
theorem expected_five_short_even_tail1442 {b:ℕ} (hb:10≤b) (he:b%2=0) :
    expected 5 b (b+2)=5*(b/2)-1 := by
  obtain ⟨n,rfl⟩ : ∃ n:ℕ,b=2*n := ⟨b/2,by omega⟩
  have hn : 5≤n := by omega
  have hnZ : (5:ℤ)≤n := by exact_mod_cast hn
  have hD : 5+2*n+(2*n+2)-2=4*n+5 := by omega
  have h2 : 2*n/2=n := by omega
  rw [h2]
  change 5*(2*n)*(2*n+2) ⌈/⌉ (5+2*n+(2*n+2)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<4*n+5) (by omega : 0<5*n-1)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 1≤5*n by omega),
      Nat.cast_sub (show 1≤5*n-1 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 1≤5*n by omega)]
    nlinarith

theorem expected_six_short_odd1442 {b:ℕ} (hb:7≤b) :
    expected 6 b (b+3)=3*b-1 := by
  have hbZ : (7:ℤ)≤b := by exact_mod_cast hb
  have hD : 6+b+(b+3)-2=2*b+7 := by omega
  change 6*b*(b+3) ⌈/⌉ (6+b+(b+3)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<2*b+7) (by omega : 0<3*b-1)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 1≤3*b by omega),Nat.cast_sub (show 1≤3*b-1 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 1≤3*b by omega)]
    nlinarith

theorem expected_eight_short_odd1442 {b:ℕ} (hb:9≤b) :
    expected 8 b (b+5)=4*b-1 := by
  have hbZ : (9:ℤ)≤b := by exact_mod_cast hb
  have hD : 8+b+(b+5)-2=2*b+11 := by omega
  change 8*b*(b+5) ⌈/⌉ (8+b+(b+5)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<2*b+11) (by omega : 0<4*b-1)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 1≤4*b by omega),Nat.cast_sub (show 1≤4*b-1 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 1≤4*b by omega)]
    nlinarith

theorem expected_twelve_short_odd_tail1442 {b:ℕ} (hb:19≤b) :
    expected 12 b (b+9)=6*b-2 := by
  have hbZ : (19:ℤ)≤b := by exact_mod_cast hb
  have hD : 12+b+(b+9)-2=2*b+19 := by omega
  change 12*b*(b+9) ⌈/⌉ (12+b+(b+9)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<2*b+19) (by omega : 0<6*b-2)]
  constructor
  · apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 2≤6*b by omega),Nat.cast_sub (show 1≤6*b-2 by omega)]
    nlinarith
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 2≤6*b by omega)]
    nlinarith

#print axioms expected_five_short_even_tail1442
#print axioms expected_six_short_odd1442
#print axioms expected_eight_short_odd1442
#print axioms expected_twelve_short_odd_tail1442
end RectangularH3.WidthStep
