import U4OriginalHighNearSquareAndInteriorActualFull75AndTrueGShapeDec27R2
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @V24Central.upTo135
#print axioms V24Central.upTo135
#check @V24Central.nearSquare
#print axioms V24Central.nearSquare
#check @V24Central.original_high_middle_pays_the_native_full75_actual_genuine_hit_dec27
#print axioms V24Central.original_high_middle_pays_the_native_full75_actual_genuine_hit_dec27
#check @V24Central.original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27
#print axioms V24Central.original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27
example {a b c:ℕ}(ha:480≤a)(ab:a≤b)(thin:b≤2*a)(sq:102*b≤(c-L a b-9)^2)(rt:c+135≤2*L a b) : rosterFull75ActualHit1353 a b c :=
 V24Central.original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27 ha ab thin sq rt

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
#check @original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
#print axioms original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
#check @original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
#print axioms original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
example {a b c:ℕ}(s:Strict a b c)(remain:RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c):
 (220≤a→480≤b→c+135≤2*L a b→2*(c-L a b)<b) ∧
 (480≤a→b≤2*a→c+135≤2*L a b→(c-L a b-9)^2<102*b) :=
 original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27 s remain
