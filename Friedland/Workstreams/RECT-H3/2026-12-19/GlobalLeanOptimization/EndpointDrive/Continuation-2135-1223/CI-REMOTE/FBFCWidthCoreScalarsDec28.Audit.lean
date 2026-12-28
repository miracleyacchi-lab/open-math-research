import FBFCWidthCoreScalarsDec28

namespace HB3WidthExactTypeAuditDec28
open RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28
example : ∀ M d : Nat, 3≤(M-3)/(d+1) → 3*d+2≤M := packet_room_from_actual_core
example : ∀ a b r m d M ell sg : Nat,
  r-b-d≤(b-M)*ell → 4*(m+1)+15*(a+30)+sg≤r-b-d → M<b :=
  reverse_width_from_actual_core
example : ∀ a b r m d M N ell sg : Nat,
  r-b-d≤(b-N)*ell → 4*(m+1)+15*(a+30)+sg≤r-b-d →
  0<2*m-b → m≤M → m≤N → d=M+N-b → b-N+d=M :=
  native_degree_from_actual_width_and_low_defect
example {a b r m : Nat} : ∀ (M d dPrev ell sg : Fin a→Nat),
  (∀i,3≤(M i-3)/(d i+1)) →
  (∀i,r-b-dPrev i≤(b-M i)*ell i) →
  (∀i,4*(m+1)+15*(a+30)+sg i≤r-b-dPrev i) →
  (∀i,3*d i+2≤M i) ∧ (∀i,M i≤b) :=
  exact_all_native_owner_scalar_room_from_the_actual_core
end HB3WidthExactTypeAuditDec28

#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.packet_room_from_actual_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.packet_room_from_actual_core
#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.reverse_width_from_actual_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.reverse_width_from_actual_core
#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.native_degree_from_actual_width_and_low_defect
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.native_degree_from_actual_width_and_low_defect
#check @RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
#print axioms RectangularH3.Backwards107.YearEnd.FBFCWidthCoreScalarsDec28.exact_all_native_owner_scalar_room_from_the_actual_core
