import U4OriginalInitialFourWholeGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @V24Central.beyond27
#print axioms V24Central.beyond27
#check @V24Central.initial4
#print axioms V24Central.initial4
#check @original_initial_four_actual_paid_is_valid_dec27
#print axioms original_initial_four_actual_paid_is_valid_dec27
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_original_initial_four_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_original_initial_four_dec27
example {a b c:ℕ}(ha:25≤a)(bw:4*a≤b)(lo:L a b+5≤c)
 (cap:c≤L a b+27 ∨ 2*(expected a b c/a)-b<14) :
 GridSpan a b c (expected a b c) := V24Central.initial4 ha bw lo cap
example : Valid OriginalInitialFourActualPaidScopeDec27 :=
 original_initial_four_actual_paid_is_valid_dec27
example (P:Scope) :
 RootPortFourth198 P ↔ RootPortFourth198
 (fun a b c=>P a b c ∧ ¬OriginalInitialFourActualPaidScopeDec27 a b c) :=
 fourth_at_every_actual_scope_is_exactly_nonpay_for_original_initial_four_dec27 P
