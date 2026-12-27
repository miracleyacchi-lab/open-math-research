import U2TheActualOriginalSparse696MarkTableAllSevenOriginalGaleRowsAndTheThreeTrueRemainingReceiverLinesInTheFixedField1009Dec27ExactFinCastR2
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open RectangularH3.Gale
open scoped BigOperators
/-- Input rows are genuine original pairs. Appending *arbitrary* actual pairs
does not weaken RawFieldDirect, because the old universal marked equations
are a subset, and the very same selected owners/coefficient matrix remain. -/
theorem an_original_raw_696_style_floor_witness_survives_unchanged_on_its_selected_owners_when_genuine_new_marked_pairs_are_appended_over_any_ring_dec27
 {F A B R R' S J:Type*}[CommRing F][Fintype A][Fintype B][Fintype S]
 (e:S→R)(inc:R→R')(G:J→S→F)(x:R→A→F)(y:R→B→F)(X:R'→A→F)(Y:R'→B→F)
 (keepX:∀t i,X (inc t) i=x t i)(keepY:∀t j,Y (inc t) j=y t j)
 (old:RawFieldDirect2135 e G x y):
 RawFieldDirect2135 (inc ∘ e) G X Y:=by
 intro u all right left rows
 apply old u
 · intro t z
   simpa only [keepX,keepY] using all t (inc z)
 · intro t i
   simpa only [Function.comp_apply,keepY] using right t i
 · intro t j
   simpa only [Function.comp_apply,keepX] using left t j
 · exact rows

def original696Embedding {R:Nat}(h:696≤R):Fin 696↪Fin R:=
 ⟨fun k=>⟨k.val,by omega⟩,fun i j eq=>Fin.ext (congrArg (fun x:Fin R=>x.val) eq)⟩
def oneMoreNativeX {R:Nat} (t:Fin R)(i:Fin 14):ℤ:=
 if h:t.val<696 then sparseX ⟨t.val,h⟩ i else if (activeAt 0).val%14=i.val then 1 else 0
def oneMoreNativeY {R:Nat} (t:Fin R)(j:Fin 55):ℤ:=
 if h:t.val<696 then sparseY ⟨t.val,h⟩ j else if (activeAt 0).val/14=j.val then 1 else 0
theorem the_eleven_original_widths_621_through_631_have_enough_critical_marks_and_pay_the_exact_same_seven_by_74_historical_floor_budget_dec27:
 (∀k:Fin 11,
  Strict 14 55 (621+k.val) ∧ 696≤expected 14 55 (621+k.val) ∧ expected 14 55 (621+k.val)≤697 ∧
  621+k.val≤expected 14 55 (621+k.val) ∧
  7*expected 14 55 (621+k.val)≤74*(expected 14 55 (621+k.val)-(621+k.val))) ∧
 ¬7*expected 14 55 632≤74*(expected 14 55 632-632):=by decide +kernel
theorem a_single_real_696_original_joint_f1009_floor_certificate_pays_all_eleven_actual_critical_widths_from_621_through_631_including_the_new_697th_mark_with_no_second_raw_computation_dec27
 (raw:RawFieldDirect2135 mark coefficient headX headY)
 (c:Nat)(lo:621≤c)(hi:c≤631):
 effectiveFloorRawPeriodHit560185 14 55 c ∧ GridSpan 14 55 c (expected 14 55 c):=by
 let u:Fin 11:=⟨c-621,by omega⟩
 have rel:621+u.val=c:=by dsimp [u];omega
 obtain ⟨st,rlo,_,cr,pay⟩:=the_eleven_original_widths_621_through_631_have_enough_critical_marks_and_pay_the_exact_same_seven_by_74_historical_floor_budget_dec27.1 u
 rw [rel] at st rlo cr pay
 let inc:=original696Embedding rlo
 let X:=@oneMoreNativeX (expected 14 55 c)
 let Y:=@oneMoreNativeY (expected 14 55 c)
 have kx(t:Fin 696)(i:Fin 14):(X (inc t) i:K)=headX t i:=by
  simp [X,inc,oneMoreNativeX,original696Embedding,headX,t.isLt]
 have ky(t:Fin 696)(j:Fin 55):(Y (inc t) j:K)=headY t j:=by
  simp [Y,inc,oneMoreNativeY,original696Embedding,headY,t.isLt]
 have w:=an_original_raw_696_style_floor_witness_survives_unchanged_on_its_selected_owners_when_genuine_new_marked_pairs_are_appended_over_any_ring_dec27 mark inc coefficient headX headY (fun t i=>(X t i:K)) (fun t j=>(Y t j:K)) kx ky raw
 have hit:effectiveFloorRawPeriodHit560185 14 55 c:=by
  exact ⟨7,0,74,1009,by decide,(inferInstance:Fact (Nat.Prime 1009)).out,cr,pay,
    mark.trans inc,sparseG,X,Y,genuine_696_input_has_the_original_floor_support_for_its_actual_seven_rows_and_all_seventyfour_slots_dec27,w⟩
 exact ⟨hit,valid_effective_floor_raw_period560185 st hit⟩
/-- At c=631 the appended pair is the unused genuine unit cell (y=0,x=2),
not a repeated mark. Each of the original 696 pairs differs in at least
one of three actual integer coordinates. -/
theorem the_single_697th_mark_on_the_true_next_width_does_not_duplicate_any_of_the_prescribed_696_original_pairs_dec27:
 oneMoreNativeX (Fin.last 696) 0=0 ∧ oneMoreNativeX (Fin.last 696) 2=1 ∧ oneMoreNativeY (Fin.last 696) 0=1 ∧
 ∀t:Fin 696,sparseX t 0≠0 ∨ sparseX t 2≠1 ∨ sparseY t 0≠1:=by decide +kernel
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
