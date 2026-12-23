import P44RankTopScope1015
namespace RectangularH3.Backwards107

/-- With a true rank-top, the remaining positive excess cannot be delivered
    by uniform periods of s independent rows: the necessary label count
    already fails.  Only the old remainder cut and arithmetic enter. -/
theorem four_p44_uniform_period_deficit1059 {b c s : ℕ}
    (hp : scopeAfterGeneralFirstExcessShort1015 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=L 4 b+s) (hs3 : 3≤s) (hh : 2*s≤L 4 b) :
    (expected 4 b c-c)*(deficit 4 b c/s)<expected 4 b c := by
  let E := deficit 4 b c
  let R := expected 4 b c
  let A := L 4 b
  change E=A+s at he
  have hEp : 0<E := by omega
  have htop' : c≤R*A/E := by
    rw [htop]
    exact min_le_right _ _
  have hcE : c*E≤R*A := (Nat.le_div_iff_mul_le hEp).mp htop'
  have hRc : c≤R := by
    by_contra! h
    have hmul : (R+1)*E≤c*E := Nat.mul_le_mul_right E (by omega)
    have hAE : R*A≤R*E := Nat.mul_le_mul_left R (by omega)
    rw [Nat.add_mul,one_mul] at hmul
    omega
  have hQ : R-c+c=R := by omega
  rw [Nat.mul_comm c E] at hcE
  have hSlack : R*A-E*c+(E*c)=R*A := by omega
  have hnot : ¬remainderActualHit2258 4 b c :=
    p44_scope_no_hit1015 hp _ (by
      have hm : p44ActualCutList1015[48]'(by decide) ∈ p44ActualCutList1015 := List.getElem_mem _
      exact hm)
  have hrem : (R-c)*(A%s)>R*A-E*c := by
    by_contra! h
    apply hnot
    unfold remainderActualHit2258
    rw [show deficit 4 b c-L 4 b=s by omega]
    exact ⟨hs3,hh,h⟩
  have hMod : E%s=A%s := by rw [he,Nat.add_mod_right]
  have hEq : s*(E/s)+A%s=E := by
    rw [←hMod,Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hRprod : (R-c)*E= (R*A-E*c)+R*s := by
    have hmul := congrArg (fun v : ℕ=>v*E) hQ
    rw [Nat.add_mul,Nat.mul_comm c E] at hmul
    have hRE : R*E=R*A+R*s := by rw [he,Nat.mul_add]
    omega
  change (R-c)*(E/s)<R
  by_contra! h
  have hh1 : s*R≤s*((R-c)*(E/s)) := Nat.mul_le_mul_left s h
  have hh2 : s*((R-c)*(E/s))+(R-c)*(A%s)=(R-c)*E := by
    calc
      _ = (R-c)*(s*(E/s)+A%s) := by ring
      _ = _ := by rw [hEq]
  have hh3 : s*R=R*s := Nat.mul_comm _ _
  omega

#print axioms four_p44_uniform_period_deficit1059
end RectangularH3.Backwards107
