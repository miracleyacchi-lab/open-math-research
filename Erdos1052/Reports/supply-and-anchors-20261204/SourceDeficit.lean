import Std

/- Integer consequences of the 5-adic truncation estimate. The forest
construction and estimates establishing the two hypotheses remain on paper. -/
namespace Erdos1052.SourceDeficit

theorem gapGrowth (K : Nat) (S : Nat → Nat) (r : Nat) (base : S 0 = 0)
    (step : ∀ i, i < r → S (i+1) ≤ 2*S i+K) : K+S r ≤ K*2^r := by
  induction r with
  | zero => simp [base]
  | succ r ih =>
    have prev := ih (fun i hi => step i (by omega))
    have bound := step r (by omega)
    calc
      K + S (r+1) ≤ (K + S r) * 2 := by omega
      _ ≤ (K * 2^r) * 2 := Nat.mul_le_mul_right _ prev
      _ = K * 2^(r+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem deficitCeiling (e d r : Nat) (S : Nat → Nat) (hd : 0 < d)
    (base : S 0 = 0) (sum : e = d+S r)
    (gap : ∀ i, i < r → S (i+1) ≤ 2*S i+(3*d+1))
    (count : 2^r < 2*5^d) : e < 8*d*5^d := by
  have bound := gapGrowth (3*d+1) S r base gap
  have hk : 3*d+1 ≤ 4*d := by omega
  have positive : 0 < 4*d := by omega
  calc
    e ≤ (3*d+1) + S r := by omega
    _ ≤ (3*d+1) * 2^r := bound
    _ ≤ (4*d) * 2^r := Nat.mul_le_mul_right _ hk
    _ < (4*d) * (2*5^d) := Nat.mul_lt_mul_of_pos_left count positive
    _ = 8*d*5^d := by
      have : 4*d*(2*5^d) = (4*2)*(d*5^d) := by ac_rfl
      rw [this]; simp [Nat.mul_assoc]

theorem pairFails (e x d W shared B : Nat)
    (deficit : e = W+d) (supply : B+shared = W+x) (ceiling : e < 8*d*5^d)
    (outside : 8*x*5^x ≤ e) : B < e := by
  by_cases decision : B < e
  · exact decision
  · have hdx : d ≤ x := by omega
    have power : 5^d ≤ 5^x := Nat.pow_le_pow_right (by decide) hdx
    have mono : 8*d*5^d ≤ 8*x*5^x :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 hdx) power
    omega

#print axioms gapGrowth
#print axioms deficitCeiling
#print axioms pairFails
end Erdos1052.SourceDeficit
