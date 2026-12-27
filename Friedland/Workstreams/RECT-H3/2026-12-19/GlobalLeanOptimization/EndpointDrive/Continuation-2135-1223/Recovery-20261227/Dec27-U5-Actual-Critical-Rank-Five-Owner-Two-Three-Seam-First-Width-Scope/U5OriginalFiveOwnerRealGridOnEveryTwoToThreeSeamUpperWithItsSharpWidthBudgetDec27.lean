import U4FiveOwnerNativeScalarTestWholeTwoToThreeSeamsDec27R2
import U2U4FiveOwnerBalancedQuotaUpToHeightSevenFromOnlyTheOriginalNaturalBudgetsDec27
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.PaperPencil
set_option maxHeartbeats 1800000
/-- The native height and the true mean-row reserve are consequences, not additional
hypotheses. No fourth-axis lower bound is transferred to the small fifth axes. -/
theorem u5_actual_critical_rank_pays_five_owner_between_two_and_three_seams_dec27
    {a b c : ℕ} (st : Strict a b c) (ha : 13 ≤ a) (ua : a ≤ 24) (hb : 65 ≤ b)
    (width : 14 ≤ a ∨ 117 ≤ b)
    (elo : 2*L a b ≤ deficit a b c) (ehi : deficit a b c ≤ 3*L a b) :
    Bank29.Accept89 a b c 4 := by
  let l := L a b
  let r := expected a b c
  let E := deficit a b c
  let w := 3*b+2*a
  have ab := st.ordered₁
  have ld : l=a+b-2 := rfl
  have lp : 0 < l := by omega
  have bp : 0 < b := by omega
  have rr : r ≤ a*b := (strict_rank_range0143 st).2.le
  have ar : E+r=a*b := Nat.sub_add_cancel rr
  have el : 2*l≤E := elo
  have eu : E≤3*l := ehi
  have wd : w=3*b+2*a := rfl
  have aw : 12*b+9*a≤a*b := by
    rcases width with x|x
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le x
      have p := Nat.mul_le_mul_left i hb
      nlinarith only [p,hb]
    · by_cases t : a=13
      · subst a; omega
      have ax : 14≤a := by omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ax
      have p := Nat.mul_le_mul_left i hb
      nlinarith only [p,hb]
  have rlow : 3*w+6 ≤ r := by omega
  have five : w ≤ 5*l := by omega
  have rp : 0 < r := by omega
  have den : a+b+c-2=l+c := by omega
  have dp : 0<l+c := by omega
  have raw : (r-1)*(l+c)<a*b*c := by
    by_contra! bad
    have z : r≤r-1 := by
      change expected a b c≤r-1
      unfold expected
      rw [den]
      apply (ceilDiv_le_iff_le_mul dp).mpr
      rwa [Nat.mul_comm (l+c) (r-1)]
    omega
  have pred : r-1+1=r := by omega
  have lower : (r-1)*l<c*(E+1) := by
    rw [←ar] at raw
    have p:=congrArg (fun n:ℕ=>n*c) pred
    nlinarith only [p,raw]
  have gap : w < c := by
    have left := Nat.mul_le_mul_right l (show 3*w+5≤r-1 by omega)
    have right := Nat.mul_le_mul_left c (show E+1≤3*l+1 by omega)
    have goal : w*(3*l+1)<c*(3*l+1) := by nlinarith only [left,right,lower,five]
    exact Nat.lt_of_mul_lt_mul_right goal
  have height : 2*l ≤ c := by omega
  have budget : c*E ≤ r*l :=
    (paper_expected_two_rank_bounds_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega)
        (by omega) rr).1
  have c2 : 2*c≤r := by
    have first := Nat.mul_le_mul_left c el
    have z : (2*c)*l ≤ r*l := by nlinarith only [budget,first]
    exact Nat.le_of_mul_le_mul_right z lp
  have room : c+E ≤ r := by omega
  have coef : 2*(a+2)≤l := by omega
  have decomp : (l-2*(a+2)) + 2*(a+2)=l := Nat.sub_add_cancel coef
  have alt : 2*(a+2)*E+5*(b-8)*l ≤ (E+c)*l := by
    have one := Nat.mul_le_mul_left (l-2*(a+2)) el
    have two := Nat.mul_le_mul_right l (show 5*(b-8) ≤ 2*(l-2*(a+2))+c by omega)
    have three := congrArg (fun n:ℕ=>n*E) decomp
    nlinarith only [one,two,three]
  have dos : 2≤(E+4)/b+1 := by
    have x : 1 ≤ (E+4)/b := (Nat.le_div_iff_mul_le bp).mpr (by omega)
    omega
  have seven : (E+4)/b+1 ≤ 7 := by
    have z : (E+4)/b < 7 := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
    omega
  have reserve : 4*((E+4)/b+1)*(a-5)+16 ≤ (b-1)*(a-7) := calc
    _ ≤ 28*(a-5)+16 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ 64*(a-7) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have feas := Bank29.u2_u4_five_owner_quota_from_the_literal_balanced_height_and_the_three_native_natural_budgets_dec27 a b E (by omega) dos seven (by omega) reserve
  exact ⟨by omega,by omega,feas,Or.inl (original_five_owner_native_scalar_test_from_exact_last_budget_dec27 (by omega) (by omega) ab elo ehi height room alt)⟩
theorem u5_entire_original_two_to_three_seam_fifth_except_narrow_axis_thirteen_pays_true_grid_dec27
    {a b c : ℕ} (st : Strict a b c) (ha : 13 ≤ a) (ua : a ≤ 24) (hb : 65 ≤ b)
    (width : 14 ≤ a ∨ 117 ≤ b)
    (elo : 2*L a b ≤ deficit a b c) (ehi : deficit a b c ≤ 3*L a b) :
    GridSpan a b c (expected a b c) :=
  Bank29.apply89 st (u5_actual_critical_rank_pays_five_owner_between_two_and_three_seams_dec27 st ha ua hb width elo ehi)
#check @u5_entire_original_two_to_three_seam_fifth_except_narrow_axis_thirteen_pays_true_grid_dec27
#print axioms u5_actual_critical_rank_pays_five_owner_between_two_and_three_seams_dec27
#print axioms u5_entire_original_two_to_three_seam_fifth_except_narrow_axis_thirteen_pays_true_grid_dec27
end RectangularH3.Backwards107.YearEnd
