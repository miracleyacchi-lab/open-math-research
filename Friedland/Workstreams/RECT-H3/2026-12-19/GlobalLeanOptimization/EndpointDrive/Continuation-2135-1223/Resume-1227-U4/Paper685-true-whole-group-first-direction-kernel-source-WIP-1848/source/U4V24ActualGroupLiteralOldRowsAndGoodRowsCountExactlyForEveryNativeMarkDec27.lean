import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace RectangularH3.PaperPencil.V24GroupRowsDec27
open scoped BigOperators Classical
noncomputable section

/-- Every previous foreign point supplied one ξ-row, its own point
supplies all e directions. This is the literal row count of §6.70. -/
def rows (e:ℕ){g:ℕ}(i j:Fin g):ℕ := 1+(if i=j then e-1 else 0)

abbrev PriorLabels (e:ℕ){g:ℕ}(i j:Fin g) :=
 Σ t:{t:Fin g // t<j},Fin (rows e i t.1)
abbrev GoodLabels (e:ℕ){g:ℕ}(good:Fin g→Prop)(i:Fin g) :=
 Σ t:{t:Fin g // good t},Fin (rows e i t.1)

theorem own_rows_dec27 {e g:ℕ}(he:0<e)(i:Fin g):rows e i i=e:=by
  simp [rows];omega
theorem foreign_rows_dec27 {e g:ℕ}(i j:Fin g)(h:i≠j):rows e i j=1:=by
  simp [rows,h]

theorem previous_stage_label_count_dec27 {g:ℕ}(j:Fin g):
    Fintype.card {i:Fin g // i<j}=j.val:=by
  classical
  let f:Fin j.val≃{i:Fin g // i<j}:=
   {toFun:=fun i=>⟨⟨i.val,i.isLt.trans j.isLt⟩,i.isLt⟩,
    invFun:=fun i=>⟨i.1.val,i.2⟩,
    left_inv:=by intro i;rfl,
    right_inv:=by intro i;rfl}
  exact (Fintype.card_congr f).symm.trans Fintype.card_fin

/-- Counting the actual previous rows, not a rank assumption. At the
owner's own stage there were precisely j earlier foreign rows.
At any other stage the previous list contains at most one owner
block, hence between j and j+e−1 true labels. -/
theorem previous_stage_owner_card_exact_dec27 {e g:ℕ}(j:Fin g):
    Fintype.card (PriorLabels e j j)=j.val:=by
  classical
  rw [Fintype.card_sigma]
  have all (t:{t:Fin g // t<j}):rows e j t.1=1:=
    foreign_rows_dec27 j t.1 (ne_of_gt t.2)
  simp only [Fintype.card_fin,all,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact previous_stage_label_count_dec27 j

theorem previous_stage_any_owner_card_upper_dec27 {e g:ℕ}(i j:Fin g):
    Fintype.card (PriorLabels e i j)≤j.val+(e-1):=by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,rows,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,previous_stage_label_count_dec27]
  by_cases hi:i<j
  · let t:{t:Fin g // t<j}:=⟨i,hi⟩
    have h (x:{t:Fin g // t<j}):(i=x.1)=(t=x):=propext ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true,add_le_add_iff_left,le_refl]
  · have no (x:{t:Fin g // t<j}):i≠x.1:=fun h=>hi (h.symm ▸ x.2)
    simp [no]

/-- All good-stage rows across all actual recipients have exact count
|good|*(g+e−1). The rank proof is the separate true block-independence
result, not here. -/
theorem genuine_good_row_count_all_recipients_dec27 {e g:ℕ}
 (good:Fin g→Prop):
    (∑ i:Fin g,Fintype.card (GoodLabels e good i))=
    (Fintype.card {j:Fin g // good j})*(g+(e-1)) := by
  classical
  simp only [GoodLabels,Fintype.card_sigma,Fintype.card_fin]
  rw [Finset.sum_comm]
  have all (t:{t:Fin g // good t}):∑ i:Fin g,rows e i t.1=g+(e-1):=by
     simp [rows,Finset.sum_add_distrib,Finset.sum_ite_eq]
  simp only [all,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms previous_stage_owner_card_exact_dec27
#print axioms previous_stage_any_owner_card_upper_dec27
#print axioms genuine_good_row_count_all_recipients_dec27
end
end RectangularH3.PaperPencil.V24GroupRowsDec27
