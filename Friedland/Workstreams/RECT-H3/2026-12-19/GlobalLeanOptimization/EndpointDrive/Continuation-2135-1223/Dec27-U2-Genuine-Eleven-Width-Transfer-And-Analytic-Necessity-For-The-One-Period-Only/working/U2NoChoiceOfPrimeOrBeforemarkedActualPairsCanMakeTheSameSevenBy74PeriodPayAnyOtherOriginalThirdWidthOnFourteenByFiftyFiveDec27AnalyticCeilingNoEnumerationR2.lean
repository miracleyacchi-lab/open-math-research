import U2TheMarkedRawFieldDensityAtEveryNativeCriticalShapeNeedsNoScopeOrGenericMarkOrPrepaidPeriodSupplyDec26R5
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale
open scoped Nat
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
/-- Necessity for this PRECISE period shape. Different denominators stay
untouched; no universal negative assertion about #133 is made. -/
theorem the_genuine_seven_by_seventyfour_original_period_on_fourteen_by_fiftyfive_can_only_meet_both_unrounded_budgets_in_the_exact_eleven_critical_widths_621_to_631_dec27
 {K:Type*}[Field K]{c:Nat}(st:Strict 14 55 c)
 (paid:7*expected 14 55 c≤74*(expected 14 55 c-c))
 (e:Fin 74↪Fin (expected 14 55 c))(G:Fin 7→Fin 74→K)
 (x:Fin (expected 14 55 c)→Fin 14→K)(y:Fin (expected 14 55 c)→Fin 55→K)
 (raw:RawFieldDirect2135 e G x y):621≤c ∧ c≤631:=by
 have lowerD (pos:67≤deficit 14 55 c):74*(deficit 14 55 c-67)≤7*deficit 14 55 c:=by
   have ex:deficit 14 55 c=L 14 55+(deficit 14 55 c-67):=by change deficit 14 55 c=67+(deficit 14 55 c-67);omega
   exact u2_every_actual_unrestricted_original_raw_Gale_period_over_any_field_has_the_same_required_unrounded_excess_density_at_critical_rank_dec26 st ex e G x y raw
 -- An analytic ceiling argument; no search over c or marked matrices.
 let r:=expected 14 55 c
 let E:=deficit 14 55 c
 have mass:r+E=770:=(m2_true_ceil_pays_712_1011 st).1
 have ep:E≤74:=by
  by_cases h:67≤E
  · have imp:=lowerD h
    change 74*(E-67)≤7*E at imp
    omega
  · omega
 have rr:696≤r:=by omega
 have cr:c≤r:=by
  change 7*r≤74*(r-c) at paid
  by_contra! no
  have k:r-c=0:=Nat.sub_eq_zero_of_le (by omega)
  omega
 have payoff:74*c≤67*r:=by
  change 7*r≤74*(r-c) at paid
  omega
 have re:r=770*c ⌈/⌉ (67+c):=by
  unfold r expected
  congr 1
  omega
 have den:0<67+c:=by omega
 have sharp:(67+c)*(r-1)<770*c:=by
  by_contra! no
  have e:770*c ⌈/⌉ (67+c)≤r-1:=(ceilDiv_le_iff_le_mul den).mpr no
  rw [←re] at e
  omega
 have rsplit:r-1+1=r:=by omega
 have tight:r*(67+c)<770*c+(67+c):=by
  calc
   r*(67+c)=(67+c)*(r-1)+(67+c):=by
    conv_lhs=>rw [←rsplit]
    ring
   _< _:=Nat.add_lt_add_right sharp _
 constructor
 · have cut:695≤r-1:=by omega
   have lo:=Nat.mul_le_mul_left (67+c) cut
   nlinarith only [lo,sharp]
 · by_contra! no
   have high:632≤c:=by omega
   have cp:=Nat.mul_le_mul_right c high
   have p:=Nat.mul_le_mul_right (67+c) payoff
   have t:=Nat.mul_lt_mul_of_pos_left tight (by decide:0<67)
   nlinarith only [cp,p,t,high]
end RectangularH3.Backwards107.YearEnd
