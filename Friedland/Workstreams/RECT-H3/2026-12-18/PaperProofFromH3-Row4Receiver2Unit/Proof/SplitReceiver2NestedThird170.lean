import SplitReceiver2CompactThird169

namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

def r2NestedSlots (s : Fin 12) : Fin 39 :=
  ⟨( #[12,13,14,15,16,17,19,20,21,22,23,32] : Array ℕ)[s.val]! % 39, Nat.mod_lt _ (by decide)⟩

def r2NestedThirdReceipt (s : Fin 12) : List ℕ := match s.val with
  | 0 => [269,270,271,272,273,274,275,276,277,278,279,280,281,26,26,26,26,26,26,26,26,26,26,26,26,26,26]
  | 1 => [282,283,284,285,286,287,288,289,290,291,292,293,294,27,27,27,27,27,27,27,27,27,27,27,27,27,27]
  | 2 => [295,296,297,298,299,300,301,302,303,304,305,306,307,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  | 3 => [308,309,310,311,312,313,314,315,316,317,318,319,320,29,29,29,29,29,29,29,29,29,29,29,29,29,29]
  | 4 => [321,322,323,324,325,326,327,328,329,330,331,332,333,30,30,30,30,30,30,30,30,30,30,30,30,30,30]
  | 5 => [334,335,336,337,338,339,340,341,342,343,344,345,346,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
  | 6 => [353,354,355,356,357,358,13,13,13,13,13,13,13,13,13,13,13,13,13,573,573,573,573,573,573,573,573]
  | 7 => [359,360,361,362,363,364,14,14,14,14,14,14,14,14,14,14,14,14,14,574,574,574,574,574,574,574,574]
  | 8 => [365,366,367,368,369,370,15,15,15,15,15,15,15,15,15,15,15,15,15,575,575,575,575,575,575,575,575]
  | 9 => [371,372,373,374,375,376,377,16,16,16,16,16,16,16,16,16,16,16,16,16,577,577,577,577,577,577,577]
  | 10 => [378,379,380,381,382,383,384,17,17,17,17,17,17,17,17,17,17,17,17,17,578,578,578,578,578,578,578]
  | 11 => [486,487,488,489,490,491,492,493,494,495,37,37,37,37,37,37,37,37,37,565,565,565,565,565,565,565,565]
  | _ => []

def r2NestedSections : Fin 12 → List ThirdRun
  | 0 => [⟨269,13,true⟩,⟨26,14,false⟩]
  | 1 => [⟨282,13,true⟩,⟨27,14,false⟩]
  | 2 => [⟨295,13,true⟩,⟨28,14,false⟩]
  | 3 => [⟨308,13,true⟩,⟨29,14,false⟩]
  | 4 => [⟨321,13,true⟩,⟨30,14,false⟩]
  | 5 => [⟨334,13,true⟩,⟨31,14,false⟩]
  | 6 => [⟨353,6,true⟩,⟨13,13,false⟩,⟨573,8,false⟩]
  | 7 => [⟨359,6,true⟩,⟨14,13,false⟩,⟨574,8,false⟩]
  | 8 => [⟨365,6,true⟩,⟨15,13,false⟩,⟨575,8,false⟩]
  | 9 => [⟨371,7,true⟩,⟨16,13,false⟩,⟨577,7,false⟩]
  | 10 => [⟨378,7,true⟩,⟨17,13,false⟩,⟨578,7,false⟩]
  | 11 => [⟨486,10,true⟩,⟨37,9,false⟩,⟨565,8,false⟩]
  | _ => []

def r2NestedThirdRuns : ThirdSeatRuns (2:Fin 15) 12 27 := ⟨r2NestedSlots,r2NestedSections⟩

set_option maxHeartbeats 1000000 in
theorem r2_nested_third_check (s : Fin 12) : r2NestedThirdRuns.check s=true := by
  fin_cases s <;> decide +kernel

def r2NestedThird (s : Fin 12) (j : Fin 27) : Fin 593 :=
  r2NestedThirdRuns.mark r2_nested_third_check s j

set_option maxHeartbeats 1000000 in
theorem r2_nested_third_labels_receipt (s : Fin 12) :
    r2NestedThirdRuns.labels s=r2NestedThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r2_nested_third_mark_receipt (s : Fin 12) (j : Fin 27) :
    (r2NestedThird s j).val=(r2NestedThirdReceipt s)[j.val]! := by
  let h : j.val<(r2NestedThirdRuns.labels s).length :=
    (r2NestedThirdRuns.length_of_check s (r2_nested_third_check s)).symm ▸ j.isLt
  have he := r2_nested_third_labels_receipt s
  have h' : j.val<(r2NestedThirdReceipt s).length := he ▸ h
  change (r2NestedThirdRuns.labels s)[j.val]'h=(r2NestedThirdReceipt s)[j.val]!
  exact (List.getElem_of_eq he h).trans (getElem!_pos (r2NestedThirdReceipt s) j.val h').symm

theorem r2_nested_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 2,vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (s : Fin 12) (j : Fin 27) : vecMul (z (r2NestedThird s j)) G=axis (r2NestedSlots s) :=
  r2NestedThirdRuns.factor_of_full r2_nested_third_check z G hfull s j

/-- Unit and nested families coexist on the same third chart. The nested
matrix columns here are in receipt order (completion, then each ticket's
ordinary, pure and survivor columns), not a future middle matrix order. -/
theorem r2_full_third_with_units_and_nested (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead 2)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 2,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 2 t.val)) ∧
      (∀ (s j : Fin 27),
        vecMul (fun l => p (unit2Third s j,l)) G=axis (r2UnitSlots s)) ∧
      ∀ (s : Fin 12) (j : Fin 27),
        vecMul (fun l => p (r2NestedThird s j,l)) G=axis (r2NestedSlots s) := by
  obtain ⟨p,hp,hfull,hunit⟩ := r2_full_third_with_units E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
  refine ⟨p,hp,hfull,?_,r2_nested_third_of_full z G hfull⟩
  intro s j
  simpa only [r2UnitThirdRow,rawPoly,eval_X] using hunit s j

#print axioms r2_nested_third_mark_receipt
#print axioms r2_nested_third_of_full
#print axioms r2_full_third_with_units_and_nested
end
end RectangularH3.SmallWide.Split169
