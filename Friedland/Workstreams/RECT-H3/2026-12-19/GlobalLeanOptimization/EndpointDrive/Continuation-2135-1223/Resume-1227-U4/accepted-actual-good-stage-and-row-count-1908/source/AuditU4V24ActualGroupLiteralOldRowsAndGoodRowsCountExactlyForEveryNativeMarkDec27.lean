import U4V24ActualGroupLiteralOldRowsAndGoodRowsCountExactlyForEveryNativeMarkDec27
namespace RectangularH3.PaperPencil.V24GroupRowsDec27
open scoped BigOperators Classical
noncomputable section
theorem audit_own_rows_dec27 {e g:ℕ}(he:0<e) (i:Fin g):rows e i i=e := own_rows_dec27 he i
#print axioms audit_own_rows_dec27
theorem audit_foreign_rows_dec27 {e g:ℕ}(i j:Fin g) (h:i≠j):rows e i j=1 := foreign_rows_dec27 i j h
#print axioms audit_foreign_rows_dec27
theorem audit_previous_stage_label_count_dec27 {g:ℕ}(j:Fin g):
    Fintype.card {i:Fin g // i<j}=j.val := previous_stage_label_count_dec27 j
#print axioms audit_previous_stage_label_count_dec27
theorem audit_previous_stage_owner_card_exact_dec27 {e g:ℕ}(j:Fin g):
    Fintype.card (PriorLabels e j j)=j.val := previous_stage_owner_card_exact_dec27 (e:=e) j
#print axioms audit_previous_stage_owner_card_exact_dec27
theorem audit_previous_stage_any_owner_card_upper_dec27 {e g:ℕ}(i j:Fin g):
    Fintype.card (PriorLabels e i j)≤j.val+(e-1) := previous_stage_any_owner_card_upper_dec27 (e:=e) i j
#print axioms audit_previous_stage_any_owner_card_upper_dec27
theorem audit_genuine_good_row_count_all_recipients_dec27 {e g:ℕ}
 (good:Fin g→Prop):
    (∑ i:Fin g,Fintype.card (GoodLabels e good i))=
    (Fintype.card {j:Fin g // good j})*(g+(e-1)) := genuine_good_row_count_all_recipients_dec27 (e:=e) good
#print axioms audit_genuine_good_row_count_all_recipients_dec27
end
end RectangularH3.PaperPencil.V24GroupRowsDec27
