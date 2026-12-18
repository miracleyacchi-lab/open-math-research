import LaurentSecant153

/-! The three punctured-τ limits occurring at a tail evaluation.
They retain the correct signed vector, not merely its count. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {I : Type*}

def tailExp (P q h : ℕ) := P*(q-h)

/-- At evaluation h an earlier tail r is isolated at anchor r;
earlier tails strictly after the chosen anchor vanish. -/
theorem tail_earlier_piece (P q h r t : ℕ) (hP : 0<P) (hrh : r<h)
    (hh : h≤q) (htr : t≤r) (X Y : I → ℂ) :
    Tendsto (normalizedMonomial (tailExp P q h) t (tailExp P q h) (tailExp P q r) h r 1 1 X Y)
      (𝓝[≠] (0 : ℂ)) (𝓝 (if t=r then -Y else 0)) := by
  let u := tailExp P q h
  let v := tailExp P q r
  have huv : u<v := Nat.mul_lt_mul_of_pos_left (by omega) hP
  have hs : min u v=u := min_eq_left huv.le
  have ht : min h r=r := min_eq_right hrh.le
  have hden : slopeLead u v 1 1 0 ≠ 0 := by
    simp [slopeLead,hs,zero_pow (Nat.sub_ne_zero_of_lt huv)]
  have hnum : velocityLead h r X Y 0 = Y := by
    simp [velocityLead,ht,zero_pow (Nat.sub_ne_zero_of_lt hrh)]
  have hsval : slopeLead u v 1 1 0 = -1 := by
    simp [slopeLead,hs,zero_pow (Nat.sub_ne_zero_of_lt huv)]
  have hex : t+min u v≤u+min h r := by rw [hs,ht]; omega
  have hlim := normalized_monomial_limit u t u v h r 1 1 X Y hex hden
  have hpow : (0:ℂ)^(u+min h r-(t+min u v)) = if t=r then 1 else 0 := by
    rw [hs,ht]
    split
    · rename_i he
      rw [show u+r-(t+u)=0 by omega,pow_zero]
    · rename_i he
      exact zero_pow (by omega)
  simpa only [hpow,hsval,hnum,inv_neg,inv_one,neg_smul,one_smul,zero_smul,ite_smul] using hlim

/-- The core block shares the single tail-evaluation velocity color.
For anchors before h the core term vanishes; at h its entire coefficient
survives unchanged, including arbitrary core ρ coefficients. -/
theorem tail_core_piece (P q h t : ℕ) (hP : 0<P) (hh0 : 0<h) (hh : h≤q)
    (hth : t≤h) (B : ℂ) (X Y : I → ℂ) :
    Tendsto (normalizedMonomial (tailExp P q h) t (tailExp P q h) (P*q) h (q+1) 1 B X Y)
      (𝓝[≠] (0 : ℂ)) (𝓝 (if t=h then X else 0)) := by
  let u := tailExp P q h
  let v := P*q
  have huv : u<v := Nat.mul_lt_mul_of_pos_left (by omega) hP
  have hvel : h<q+1 := by omega
  have hs : min u v=u := min_eq_left huv.le
  have ht : min h (q+1)=h := min_eq_left hvel.le
  have hsval : slopeLead u v 1 B 0 = -1 := by
    simp [slopeLead,hs,zero_pow (Nat.sub_ne_zero_of_lt huv)]
  have hnum : velocityLead h (q+1) X Y 0 = -X := by
    simp [velocityLead,ht,zero_pow (Nat.sub_ne_zero_of_lt hvel)]
  have hex : t+min u v≤u+min h (q+1) := by rw [hs,ht]; omega
  have hlim := normalized_monomial_limit u t u v h (q+1) 1 B X Y hex (by rw [hsval]; norm_num)
  have hpow : (0:ℂ)^(u+min h (q+1)-(t+min u v)) = if t=h then 1 else 0 := by
    rw [hs,ht]
    split
    · rename_i he
      rw [show u+h-(t+u)=0 by omega,pow_zero]
    · rename_i he
      exact zero_pow (by omega)
  simpa only [hpow,hsval,hnum,inv_neg,inv_one,neg_smul,neg_neg,one_smul,zero_smul,ite_smul] using hlim

/-- A later tail vanishes under every anchor at or before the evaluation. -/
theorem tail_later_piece (P q h r t : ℕ) (hP : 0<P) (hhr : h<r)
    (hr : r≤q) (hth : t≤h) (X Y : I → ℂ) :
    Tendsto (normalizedMonomial (tailExp P q h) t (tailExp P q h) (tailExp P q r) h r 1 1 X Y)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  let u := tailExp P q h
  let v := tailExp P q r
  have hvu : v<u := Nat.mul_lt_mul_of_pos_left (by omega) hP
  have hs : min u v=v := min_eq_right hvu.le
  have ht : min h r=h := min_eq_left hhr.le
  have hsval : slopeLead u v 1 1 0 = 1 := by
    simp [slopeLead,hs,zero_pow (Nat.sub_ne_zero_of_lt hvu)]
  have hex : t+min u v≤u+min h r := by rw [hs,ht]; omega
  have hlim := normalized_monomial_limit u t u v h r 1 1 X Y hex (by rw [hsval]; norm_num)
  have hpow : (0:ℂ)^(u+min h r-(t+min u v)) = 0 := by
    rw [hs,ht]
    exact zero_pow (by omega)
  simpa only [hpow,zero_smul] using hlim

#print axioms tail_earlier_piece
#print axioms tail_core_piece
#print axioms tail_later_piece
end
end RectangularH3.SmallWide.Split153
