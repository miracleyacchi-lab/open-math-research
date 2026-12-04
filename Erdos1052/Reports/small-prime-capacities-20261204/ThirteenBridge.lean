import Std

namespace Erdos1052.ThirteenBridge

theorem binary_source_three (a : Nat) (odd : a%2=1) : 3 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ : ∃ k, a=2*k+1 := ⟨a/2,by omega⟩
  rw [hk, Nat.pow_succ, Nat.pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
  simp [Nat.pow_mod (2^2) k 3]

theorem five_source_thirteen (e : Nat) (residue : e%4=2) : 13 ∣ 5^e+1 := by
  obtain ⟨k,hk⟩ : ∃ k, e=4*k+2 := ⟨e/4,by omega⟩
  rw [hk, Nat.pow_add, Nat.pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
  have hp : (5^4)^k % 13 = 1 := by rw [Nat.pow_mod]; simp
  rw [hp]

theorem thirteenth_collision (e : Nat) (residue : e%4=2) :
    13^2 ∣ (5^e+1)*(103+1) := by
  obtain ⟨k,hk⟩ := five_source_thirteen e residue
  exact ⟨k*8,by rw [hk]; omega⟩

/-- A direct thirteen and an included ordinary 103 exceed singleton capacity
    at thirteen, even with other factors left entirely unspecified. -/
theorem on_support_obstruction (e rest target : Nat) (residue : e%4=2)
    (single : ¬ 13^2 ∣ target) : (5^e+1)*(103+1)*rest ≠ target := by
  intro equal
  apply single
  rw [← equal]
  exact Nat.dvd_mul_right_of_dvd (thirteenth_collision e residue) rest

theorem ratio_bridge (a e : Nat) (ha : 11≤a) (he : 8≤e) :
    1999*((2^a+1)*(5^e+1)) < 2000*(2^a*5^e) := by
  have hx : 2048 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have hy : 390625 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0<5) he
  obtain ⟨s,hs⟩ : ∃ s,2^a=2048+s := ⟨2^a-2048,by omega⟩
  obtain ⟨t,ht⟩ : ∃ t,5^e=390625+t := ⟨5^e-390625,by omega⟩
  rw [hs, ht]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- Once the binary exponent is at least twelve, the same numerical gap
    excludes the direct-thirteen branch starting already at e = 6. -/
theorem ratio_bridge_six (a e : Nat) (ha : 12≤a) (he : 6≤e) :
    1999*((2^a+1)*(5^e+1)) < 2000*(2^a*5^e) := by
  have hx : 4096 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have hy : 15625 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0<5) he
  obtain ⟨s,hs⟩ : ∃ s,2^a=4096+s := ⟨2^a-4096,by omega⟩
  obtain ⟨t,ht⟩ : ∃ t,5^e=15625+t := ⟨5^e-15625,by omega⟩
  rw [hs, ht]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

#print axioms binary_source_three
#print axioms five_source_thirteen
#print axioms thirteenth_collision
#print axioms on_support_obstruction
#print axioms ratio_bridge
#print axioms ratio_bridge_six
end Erdos1052.ThirteenBridge
