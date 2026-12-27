import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
/-- Original sparse chart: all 622 tail coordinates are DISTINCT and precisely
complement the 148 active physical cells of the original 55×14 form. -/
theorem the_148_live_cells_and_the_622_actual_unit_pair_axes_form_the_entire_770_native_cell_table_with_an_exact_explicit_inverse_dec27 :
 (∀i:Fin 770,indexOf (cellAt i)=i) ∧ (∀i:Fin 770,cellAt (indexOf i)=i):=by decide +kernel
def actualCellOrder696 : Fin 770≃Fin 770:=
 ⟨cellAt,indexOf,the_148_live_cells_and_the_622_actual_unit_pair_axes_form_the_entire_770_native_cell_table_with_an_exact_explicit_inverse_dec27.1,the_148_live_cells_and_the_622_actual_unit_pair_axes_form_the_entire_770_native_cell_table_with_an_exact_explicit_inverse_dec27.2⟩
theorem the_622_tail_unit_pairs_remove_literal_coordinates_and_no_original_active_cell_of_the_small_selected_marking_dec27 :
 Function.Injective tailAt ∧ Function.Injective activeAt ∧ ∀i j,tailAt i≠activeAt j:=by
 have both:Function.Injective cellAt:=actualCellOrder696.injective
 refine ⟨?_,?_,?_⟩
 · intro x y eq;have same:=congrArg (fun k:Fin 770=>k.val) (both eq);apply Fin.ext;change 148+x.val=148+y.val at same;omega
 · intro x y eq;exact Fin.ext (congrArg (fun k:Fin 770=>k.val) (both eq))
 · intro i j eq;have bad:=congrArg (fun k:Fin 770=>k.val) (both eq);change 148+i.val=j.val at bad;omega
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
