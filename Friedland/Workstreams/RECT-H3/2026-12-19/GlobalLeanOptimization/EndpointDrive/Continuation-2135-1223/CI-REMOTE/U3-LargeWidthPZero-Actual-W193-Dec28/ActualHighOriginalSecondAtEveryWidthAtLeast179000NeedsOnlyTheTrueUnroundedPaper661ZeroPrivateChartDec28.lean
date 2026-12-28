import ActualW193HighOriginalSecondConsumesOnlyTheOld134ListAndOld121PaidGateToRestrictItsTrueResidualDefectToTwoThrough423Dec28
import SelectedActualOriginalHighPZeroArithmeticDeclsOnExactHigh423Dec28
import OriginalHighNonpayTheOld121GateOnANonBroadAxisBoundsEveryDefectAndEveryLargeWidthPaper661PZeroMarkBillDec28

set_option maxHeartbeats 1800000
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale
open RectangularH3.Gale.HighNonpayFiniteDefectDec28

/-- The exact original native width and remaining complementary rank,
from the already checked critical ceiling mass. Not a new geometry. -/
theorem actual_high_original_width_pays_its_unrounded_volume_dec28
    {a b c d : ℕ}(st:Strict a b c)(he:deficit a b c=L a b+d):
    d*expected a b c≤deficit a b c*(expected a b c-c) := by
  let E:=deficit a b c
  let r:=expected a b c
  let l:=L a b
  change E=l+d at he
  have cap:E*c≤r*l:=(m2_true_ceil_pays_712_1011 st).2
  have pos:0<E:=by
    have ha:=st.first
    have ab:=st.ordered₁
    dsimp only [l,L] at he
    omega
  have cr:c≤r:=by
    apply Nat.le_of_mul_le_mul_left (c:=E) _ pos
    calc
      E*c≤r*l:=cap
      _≤r*E:=Nat.mul_le_mul_left _ (by omega)
      _=E*r:=Nat.mul_comm _ _
  have eq:E*(r-c)+E*c=E*r:=by rw [←Nat.mul_add,Nat.sub_add_cancel cr]
  have sum:E*r=r*l+d*r:=by rw [he,Nat.add_mul,Nat.mul_comm l r]
  change d*r≤E*(r-c)
  omega

/-- Zero remainder cannot persist in any true original high nonpay at
defect >=2. We give a literal old width witness, not another grid proof. -/
theorem actual_high_original_native_nonpay_at_defect_two_or_more_has_nonzero_remainder_dec28
    {a b c d:ℕ}(st:Strict a b c)(hd:2≤d)
    (he:deficit a b c=L a b+d)(cap:deficit a b c≤3*b)
    (hn:U2UnpaidActualHighAxisStratumDec25 a b c):0<deficit a b c%d := by
  let E:=deficit a b c
  let r:=expected a b c
  let h:=r-c
  let m:=E/d
  have ha:=hn.1
  obtain ⟨_,d',dp',he',no⟩:=hn
  have same:d'=d:=by omega
  subst d'
  have ab:=st.ordered₁
  have dp:0<d:=by omega
  have ep:0<E:=by dsimp only [E,L] at he ⊢;omega
  have bal:r+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
  have mass:14*b≤a*b:=Nat.mul_le_mul_right _ ha
  have rp:0<r:=by change E≤3*b at cap;omega
  by_contra bad
  have hz:E%d=0:=by change ¬0<E%d at bad;omega
  have eq:E=d*m:=by
    change E=d*(E/d)
    have div:=Nat.mod_add_div E d
    rw [hz,Nat.zero_add] at div
    exact div.symm
  have mb:m≤b:=by
    by_cases two:d=2
    · have e:E=a+b:=by change E=L a b+d at he;rw [two] at he;dsimp [L] at he;omega
      rw [two] at eq
      omega
    · have three:3*m≤d*m:=Nat.mul_le_mul_right _ (by omega)
      change E≤3*b at cap
      omega
  have vol:d*r≤E*h:=actual_high_original_width_pays_its_unrounded_volume_dec28 st he
  have bill:r≤m*h:=by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
    calc
      d*r≤E*h:=vol
      _=d*(m*h):=by rw [eq,Nat.mul_assoc]
  apply no
  apply (u2_every_paying_actual_ratio_iff_a_native_finite_width dp ep rp).mp
  refine ⟨m,1,by decide,mb,?_,?_⟩
  · simpa only [Nat.one_mul,Nat.mul_comm] using (show d*m≤E from eq.symm.le)
  · simpa only [Nat.one_mul] using bill

/-- The old positive-residue 679 test at d=2 pays all nonadjacent original
axes, and the only adjacent parity case is already a literal old width.
This avoids replaying the original unconditional two-excess geometry. -/
theorem actual_high_original_nonpay_outside_old_literal_679_cannot_have_defect_two_dec28
    {a b c:ℕ}(st:Strict a b c)(hb:179000≤b)
    (he:deficit a b c=L a b+2)(cap:deficit a b c≤3*b)
    (hn:U2UnpaidActualHighAxisStratumDec25 a b c)
    (miss:¬U2FullyPaid679AndTrueScalar661Dec26 a b c):False := by
  let E:=deficit a b c
  let r:=expected a b c
  let h:=r-c
  let m:=E/2
  have ha:=hn.1
  have ab:=st.ordered₁
  have e:E=a+b:=by change E=L a b+2 at he;dsimp [L] at he;omega
  have sp:0<E%2:=actual_high_original_native_nonpay_at_defect_two_or_more_has_nonzero_remainder_dec28 st (d:=2) (by decide) he cap hn
  have rem:E%2=1:=by omega
  have em:E=2*m+1:=by
    have dd:=Nat.mod_add_div E 2
    change E%2+2*m=E at dd
    omega
  have bal:r+E=a*b:=(m2_true_ceil_pays_712_1011 st).1
  have mass:14*b≤a*b:=Nat.mul_le_mul_right _ ha
  by_cases wide:a+3≤b
  · apply miss
    apply Or.inl
    apply Or.inr
    refine ⟨2,by decide,by omega,he,sp,?_,?_,?_⟩
    · rw [rem]
      omega
    · change m-1+2/(Nat.gcd 2 (E%2))+(E%2)/(Nat.gcd 2 (E%2))≤b
      simp only [rem]
      norm_num [Nat.gcd]
      omega
    · change E/(Nat.gcd 2 (E%2))+(if (E%2)/(Nat.gcd 2 (E%2))=1 then (2:ℕ).choose (E%2) else (2*2:ℕ).choose (E%2))-1≤r
      simp only [rem]
      norm_num [Nat.gcd,Nat.choose]
      omega
  · have adjacent:a+1=b:=by omega
    let q:=b-2
    have aq:a=q+1:=by dsimp only [q];omega
    have bq:b=q+2:=by dsimp only [q];omega
    have qe:E=2*q+3:=by omega
    have mq:m=q+1:=by omega
    have mult:a*b=(q+1)*(q+2):=by rw [aq,bq]
    have exp:(q+1)*(q+2)=q*(q+1)+2*q+2:=by
      rw [Nat.mul_comm (q+1) (q+2),Nat.add_mul]
      omega
    have qr:r+1=q*(q+1):=by omega
    have vol:2*r≤E*h:=actual_high_original_width_pays_its_unrounded_volume_dec28 st he
    have qh:q≤h:=by
      by_contra! small
      have up:E*(h+1)≤E*q:=Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add,Nat.mul_one] at up
      have bound:2*r+E≤E*q:=by omega
      have qmul:E*q=2*(q*(q+1))+q:=by
        calc
          E*q=(2*(q+1)+1)*q:=by rw [qe];congr 1 <;> omega
          _=2*(q*(q+1))+q:=by rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_comm (q+1) q]
      omega
    have rh:r≤m*h:=by
      have mono:q*(q+1)≤h*(q+1):=Nat.mul_le_mul_right _ qh
      rw [Nat.mul_comm h (q+1),←mq] at mono
      omega
    obtain ⟨_,d,dp,de,no⟩:=hn
    have same:d=2:=by omega
    subst d
    have ep:0<E:=by omega
    have rp:0<r:=by omega
    apply no
    apply (u2_every_paying_actual_ratio_iff_a_native_finite_width (show 0<2 by decide) ep rp).mp
    refine ⟨m,1,by decide,by omega,?_,?_⟩
    · simp only [Nat.one_mul,Nat.mul_comm m 2]
      omega
    · simpa only [Nat.one_mul] using rh

/-- Already paid old wide d=3/4: consume exactly the original accepted
integer 679 budget theorem. There is no new old-geometry computation. -/
theorem actual_high_original_nonpay_outside_old_literal_679_cannot_have_defect_three_or_four_dec28
    {a b c d:ℕ}(st:Strict a b c)(hb:179000≤b)(hd:d=3∨d=4)
    (he:deficit a b c=L a b+d)(cap:deficit a b c≤3*b)
    (hn:U2UnpaidActualHighAxisStratumDec25 a b c)
    (miss:¬U2FullyPaid679AndTrueScalar661Dec26 a b c):False := by
  have ha:=hn.1
  have sp:=actual_high_original_native_nonpay_at_defect_two_or_more_has_nonzero_remainder_dec28 st (by omega:2≤d) he cap hn
  have budget:=u2_true_third_fourth_excess_above_twenty_three_has_the_paper_679_integer_budget_or_exact_661_free_receiver st (by omega) (by omega) hd he
  rcases budget with zero|exception|pay
  · omega
  · have bad:=exception.1
    omega
  · exact miss (.inl (.inr ⟨d,by omega,by omega,he,sp,pay.1,pay.2.1,pay.2.2⟩))

/-- The real old W193 high-nonpay obligation at EVERY large width, after
actual previously paid families. Its necessary arithmetic is precisely
the p=0 budget of V24 6.61. It concludes the numeric supply conditions
only; no conditional physical theorem is counted as an accepted grid. -/
theorem actual_large_width_high_second_has_the_exact_positive_paper_661_pzero_budget_dec28
    {a b c:ℕ}(st:Strict a b c)(cap:deficit a b c≤3*b)
    (hn:U2UnpaidActualHighAxisStratumDec25 a b c)
    (miss:¬U2FullyPaid679AndTrueScalar661Dec26 a b c)
    (range:2≤deficit a b c-L a b ∧ deficit a b c-L a b≤423)
    (hb:179000≤b):
    let d:=deficit a b c-L a b
    let E:=deficit a b c
    let m:=E/d
    let s:=E%d
    5≤d ∧ d≤423 ∧ E=L a b+d ∧ 0<s ∧ s<d ∧ d+2≤b ∧
      2≤min (a-3) (b-d-1) ∧ s≤m ∧ d-s≤m-s+1 ∧ 2*m+1≤b := by
  intro d E m s
  have ha:=hn.1
  have he:E=L a b+d:=by
    dsimp [E,d]
    obtain ⟨_,old,_,he',_⟩:=hn
    omega
  have two:2≤d:=range.1
  have high:d≤423:=range.2
  have five:5≤d:=by
    by_contra! bad
    rcases (by omega:d=2∨d=3∨d=4) with h2|h34
    · exact actual_high_original_nonpay_outside_old_literal_679_cannot_have_defect_two_dec28 st hb (by simpa only [h2] using he) cap hn miss
    · exact actual_high_original_nonpay_outside_old_literal_679_cannot_have_defect_three_or_four_dec28 st hb h34 he cap hn miss
  have pos:0<s:=actual_high_original_native_nonpay_at_defect_two_or_more_has_nonzero_remainder_dec28 st two he cap hn
  obtain ⟨roof,u,sl,sm,tb,mb⟩ :=
    actual_defect_five_through_423_at_b_at_least_179000_pays_every_paper_661_p_zero_integer_bill ha st.ordered₁ hb five high (by simpa only [L] using he)
  exact ⟨five,high,he,pos,sl,roof,u,sm,tb,mb⟩

/-- An explicitly named separate physical supplier; the U2 lane is
proving this actual unrounded chart on its original mark table. We do not
claim this predicate is yet inhabited or the high branch closed. -/
def OriginalUnroundedPaper661PZeroSupplyDec28:Prop :=
  ∀ {a b c d:ℕ},Strict a b c→5≤a→2≤d→
    deficit a b c=L a b+d→
    let E:=deficit a b c;let m:=E/d;let s:=E%d
    0<s→s<d→d+2≤b→2≤min (a-3) (b-d-1)→
    s≤m→d-s≤m-s+1→2*m+1≤b→
    GridSpan a b c (expected a b c)

def U2OnlyActualRawGateOnHighNativeNonpayWithFiniteWidthAndDefectDec28(P:Scope):Prop :=
 ∀{a b c},Strict a b c→ScopeRankTopGuard0711 P a b c→deficit a b c≤3*b→L a b+5≤c→
 U2UnpaidActualHighAxisStratumDec25 a b c→¬effectiveFloorRawPeriodHit560185 a b c→
 CurrentP71.hard a b c (expected a b c)→¬U2FullyPaid679AndTrueScalar661Dec26 a b c→
 (2≤deficit a b c-L a b ∧ deficit a b c-L a b≤423)→b<179000→
 GridSpan a b c (expected a b c)

/-- A sharply separated consumer only: *assuming a true theorem of the
actual original physical p=0 chart*, the exact high residual is finite.
All original strict/scope/rank-top/cap/seam/raw/hard/nonhit guards remain. -/
theorem actual_high_original_port_iff_finite_width_and_defect_when_the_original_physical_pzero_theorem_is_supplied_dec28
    (P:Scope)(base:∀ a b c,P a b c→W193 a b c)
    (physical:OriginalUnroundedPaper661PZeroSupplyDec28):
    U2OnlyActualRawGateOnHighNativeNonpayDec25 P U2FullyPaid679AndTrueScalar661Dec26 ↔
    U2OnlyActualRawGateOnHighNativeNonpayWithFiniteWidthAndDefectDec28 P:=by
  rw [actual_original_high_second_raw_port_iff_same_genuine_guards_and_the_finite_defect_range_423_dec28 P base]
  constructor
  · intro h a b c st sc cap seam hn raw hard miss range _
    exact h st sc cap seam hn raw hard miss range
  · intro h a b c st sc cap seam hn raw hard miss range
    by_cases short:b<179000
    · exact h st sc cap seam hn raw hard miss range short
    · have budget:=actual_large_width_high_second_has_the_exact_positive_paper_661_pzero_budget_dec28 st cap hn miss range (by omega)
      dsimp only at budget
      obtain ⟨five,_,eq,sp,sl,roof,u,sm,tb,mb⟩:=budget
      exact physical st (by have ha:=hn.1;omega) (by omega) eq sp sl roof u sm tb mb
end RectangularH3.Backwards107.YearEnd
