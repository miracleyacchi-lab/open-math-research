import P44RankTopScope1015
namespace RectangularH3.Backwards107

/-- A divisible period length removes all loss from one-row rounding.
The geometry must supply the actual s-row and residual-row witnesses;
the integer label count itself has no further obstruction. -/
theorem period_capacity_exact1140 {s E L R c : ℕ}
    (hs : 0<s) (he : E=L+s) (hc : c*E≤R*L) :
    R≤((R-c)/s)*E+(((R-c)%s)*E)/s := by
  have hE : 0<E := by omega
  have hRc : c≤R := by
    by_contra! h
    have ht := Nat.mul_le_mul_right E (show R+1≤c by omega)
    have hu := Nat.mul_le_mul_left R (show L≤E by omega)
    rw [Nat.add_mul,one_mul] at ht
    omega
  have hQ : R-c+c=R := by omega
  have hmass := congrArg (fun z : ℕ => z*E) hQ
  rw [Nat.add_mul] at hmass
  have hRE : R*E=R*L+R*s := by rw [he,Nat.mul_add]
  have hk : R*s≤(R-c)*E := by omega
  have hdiv : R≤((R-c)*E)/s := (Nat.le_div_iff_mul_le hs).mpr hk
  have hm : (R-c)%s+s*((R-c)/s)=R-c := Nat.mod_add_div _ _
  have hsplit : (R-c)*E=((R-c)%s)*E+(((R-c)/s)*E)*s := by
    calc
      (R-c)*E = ((R-c)%s+s*((R-c)/s))*E := by rw [hm]
      _ = _ := by ring
  rw [hsplit,Nat.add_mul_div_right _ _ hs] at hdiv
  omega

theorem four_true_top_period_capacity1140 {b c s : ℕ}
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=L 4 b+s) (hs : 0<s) :
    expected 4 b c≤
      ((expected 4 b c-c)/s)*deficit 4 b c+
        (((expected 4 b c-c)%s)*deficit 4 b c)/s := by
  have hp : 0<deficit 4 b c := by omega
  have hc : c≤expected 4 b c*L 4 b/deficit 4 b c := by
    calc
      c = smallRankHigh0225 4 b (expected 4 b c) := htop
      _ ≤ expected 4 b c*L 4 b/deficit 4 b c := by
        unfold smallRankHigh0225 deficit
        exact Nat.min_le_right _ _
  exact period_capacity_exact1140 hs he ((Nat.le_div_iff_mul_le hp).mp hc)

#print axioms period_capacity_exact1140
#print axioms four_true_top_period_capacity1140
end RectangularH3.Backwards107
